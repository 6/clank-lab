"""Check read-stratum totals against the frozen windows and compare chr21 dosage."""
import csv
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median

from assess import SAMPLES, read_windows


def main(path):
    counts, _ = read_windows(path / "bam-windows.tsv")
    strata = {}
    with (path / "damage-counts.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            k = (r["sample"], r["group"])
            if k in strata:
                raise ValueError("duplicate stratum")
            strata[k] = (int(r["chr21"]), int(r["other_autosomes"]))
    for s in SAMPLES:
        all_chr21 = counts[s][30][21]
        if strata[s, "all"] != (all_chr21, sum(counts[s][30])-all_chr21):
            raise ValueError("autosomal totals disagree with independent first pass")
        for i in (0, 1):
            if strata[s, "length_lt60"][i] + strata[s, "length_ge60"][i] != strata[s, "all"][i]:
                raise ValueError("length strata do not cover all reads")
            if not 0 < strata[s, "terminal_CT_or_GA"][i] <= strata[s, "all"][i]:
                raise ValueError("invalid damage count")
    print("sample\tgroup\tcontrols\tchr21_reads\tother_reads\tratio")
    for s in SAMPLES[:2]:
        controls = [v for v in SAMPLES[1:] if v != s]
        for group in ("all","terminal_CT_or_GA","length_lt60","length_ge60"):
            for comparison in (controls, [v for v in controls if v != "cch176"]):
                obs = strata[s, group]
                baseline = median(Fraction(*strata[v, group]) for v in comparison)
                ratio = Fraction(*obs) / baseline
                print(s, group, ",".join(comparison), *obs, f"{float(ratio):.6f}", sep="\t")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
