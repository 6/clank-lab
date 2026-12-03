"""Predict expected chr21 alignments from other chromosomes with matched reference content."""
import csv
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from statistics import median

from assess import SAMPLES


def matched(results, subject, minimum_map):
    subjects = [s for s in SAMPLES[1:] if s != subject]
    bins = Counter()
    counts = {}
    with (results / "bam-windows.tsv").open() as f, (results / "reference.tsv").open() as ref:
        for r, a in zip(csv.DictReader(f, delimiter="\t"), csv.DictReader(ref, delimiter="\t"), strict=True):
            if any(r[k] != a[k] for k in ("chrom", "start", "end")):
                raise ValueError("misaligned window tables")
            width = int(r["end"]) - int(r["start"])
            acgt, gc = int(a["acgt"]), int(a["gc"])
            map_mean = Fraction(a["map_mean"])
            if (width != 1_000_000 or 10 * acgt < 9 * width or
                    Fraction(a["map_covered_fraction"]) < Fraction(9, 10) or map_mean < Fraction(str(minimum_map))):
                continue
            # 2-percentage-point GC classes and 5-point mappability classes.
            group = (50 * gc // acgt, min(19, int(20 * map_mean)))
            part = "chr21" if r["chrom"] == "21" else "other"
            key = (part, group)
            bins[key] += 1
            row = counts.setdefault(key, Counter())
            row.update({s: int(r[s + "_q30"]) for s in SAMPLES})
    groups = [g for part, g in bins if part == "chr21" and bins[("other", g)] >= 5]
    if not groups:
        print(f"{subject}\t{minimum_map:.3f}\t0\t0\t0\tNA\tNA")
        return
    n21 = sum(bins["chr21", g] for g in groups)
    other = sum(bins["other", g] for g in groups)
    obs = sum(counts["chr21", g][subject] for g in groups)
    ratios = []
    for s in subjects:
        exp = sum(counts["chr21", g][s] * Fraction(counts["other", g][subject], counts["other", g][s]) for g in groups)
        ratios.append(obs / exp)
    print(f"{subject}\t{minimum_map:.3f}\t{n21}\t{other}\t{obs}\t{float(median(ratios)):.6f}\t" +
          ",".join(f"{s}={float(r):.6f}" for s, r in zip(subjects, ratios)))


if __name__ == "__main__":
    print("sample\tminimum_mean_map\tchr21_windows\tnon21_windows\tchr21_reads\tmedian_ratio\tper_control")
    for sample in SAMPLES[:2]:
        for threshold in (0.90, 0.925, 0.95):
            matched(Path(sys.argv[1]), sample, threshold)
