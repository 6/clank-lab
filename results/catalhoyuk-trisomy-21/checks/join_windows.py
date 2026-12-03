"""Assemble same-coordinate BAM windows into one compact table."""
import csv
import sys
from pathlib import Path

SAMPLES = ("cch130", "cch135", "cch146", "cch176", "cch131")


def join(directory, out):
    datasets = []
    for sample in SAMPLES:
        with (directory / f"{sample}.windows.tsv").open() as f:
            datasets.append(list(csv.DictReader(f, delimiter="\t")))
    w = csv.writer(out, delimiter="\t", lineterminator="\n")
    w.writerow(["chrom", "start", "end"] +
               [f"{s}_{q}" for s in SAMPLES for q in ("q30", "q40")])
    for rows in zip(*datasets, strict=True):
        coords = {tuple(row[k] for k in ("chrom", "start", "end")) for row in rows}
        if len(coords) != 1:
            raise ValueError("reference coordinates disagree between samples")
        w.writerow([*coords.pop(), *(row[q] for row in rows for q in ("q30", "q40"))])


if __name__ == "__main__":
    join(Path(sys.argv[1]), sys.stdout)
