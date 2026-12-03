"""Chromosome 21 ratio of cch130 and cch158 within damage, length and flow-cell strata.

usage: python3 strata.py DATA_DIR > strata.tsv
Reads damage-counts.tsv and flowcells.tsv (the five individuals of the fixed test)
and damage-counts-cch158.tsv and flowcells-cch158.tsv (from damage_counts.py and
bam_counts.py on cch158's BAM). Each ratio is the case's chromosome 21 odds divided
by the median odds of cch135, cch146, cch176 and cch131 in the same stratum
(and, as a last row, of the three without cch176, a relative of both cases).
"""
import csv
import sys
from pathlib import Path
from statistics import median

FIXED = ("cch135", "cch146", "cch176", "cch131")


def main(d):
    d = Path(d)
    strata = {}
    for name in ("damage-counts.tsv", "damage-counts-cch158.tsv"):
        with (d / name).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                strata[r["sample"], r["group"]] = (int(r["chr21"]), int(r["other_autosomes"]))
    flow = {}
    for name in ("flowcells.tsv", "flowcells-cch158.tsv"):
        with (d / name).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                v = flow.setdefault((r["sample"], "flowcell_" + r["flowcell"]), [0, 0])
                v[0 if r["chrom"] == "21" else 1] += int(r["q30"]) if r["chrom"].isdigit() and 1 <= int(r["chrom"]) <= 22 else 0
    strata.update({k: tuple(v) for k, v in flow.items()})
    groups = sorted({g for (_, g) in strata})
    print("case\tstratum\tchr21_reads\tother_reads\tratio")
    for case in ("cch130", "cch158"):
        for g in groups:
            if (case, g) not in strata or not all((s, g) in strata for s in FIXED):
                continue
            k, n = strata[case, g]
            ratio = (k / n) / median(strata[s, g][0] / strata[s, g][1] for s in FIXED)
            print(f"{case}\t{g}\t{k}\t{n}\t{ratio:.4f}")
        k, n = strata[case, "all"]
        ratio = (k / n) / median(strata[s, "all"][0] / strata[s, "all"][1] for s in FIXED if s != "cch176")
        print(f"{case}\tall_without_cch176\t{k}\t{n}\t{ratio:.4f}")


if __name__ == "__main__":
    main(sys.argv[1])
