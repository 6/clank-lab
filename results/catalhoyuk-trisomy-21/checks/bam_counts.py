"""Count retained starts in non-overlapping 1 Mb windows of the ENA consensus BAM."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

import pysam


def count(path, destination, flow_output):
    flow = defaultdict(lambda: [0] * 23)
    levels = (30, 40)
    with pysam.AlignmentFile(path, "rb") as bam:
        ids = {i: int(name.removeprefix("chr")) for i, name in enumerate(bam.references)
               if name.removeprefix("chr") in {str(n) for n in range(1, 23)}}
        if set(ids.values()) != set(range(1, 23)) or len(ids) != 22:
            raise ValueError("expected one reference per autosome")
        widths = {rid: bam.lengths[rid] for rid in ids}
        counts = {q: {rid: [0] * ((size + 999_999) // 1_000_000)
                      for rid, size in widths.items()} for q in levels}
        for record in bam.fetch(until_eof=True):
            rid = record.reference_id
            if rid not in ids or record.flag & 0xF04 or record.mapping_quality < 30:
                continue
            name = record.query_name.split(":", 3)
            cell = name[2] if len(name) == 4 else "unresolved"
            flow[cell][ids[rid]] += 1
            index = record.reference_start // 1_000_000
            counts[30][rid][index] += 1
            if record.mapping_quality >= 40:
                counts[40][rid][index] += 1
    with destination.open("w") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(("chrom", "start", "end", "q30", "q40"))
        for rid, chrom in sorted(ids.items(), key=lambda item: item[1]):
            for i, n in enumerate(counts[30][rid]):
                writer.writerow((chrom, i * 1_000_000, min((i+1) * 1_000_000, widths[rid]),
                                 n, counts[40][rid][i]))

    with flow_output.open("w") as out:
        w = csv.writer(out, delimiter="\t", lineterminator="\n")
        w.writerow(("flowcell", "chrom", "q30"))
        for cell, row in sorted(flow.items()):
            for c in range(1, 23):
                w.writerow((cell, c, row[c]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bam", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("flow_output", type=Path)
    args = parser.parse_args()
    count(args.bam, args.output, args.flow_output)
