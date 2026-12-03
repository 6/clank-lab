"""Plant a diploid-sized chr21 by thinning the case counts, preserving MAPQ nesting."""
import csv
import sys
from pathlib import Path


def main():
    source, output = map(Path, sys.argv[1:])
    with source.open() as f, output.open("w") as out:
        rows = csv.DictReader(f, delimiter="\t")
        w = csv.DictWriter(out, rows.fieldnames, delimiter="\t", lineterminator="\n")
        w.writeheader()
        for row in rows:
            if row["chrom"] == "21":
                for k in ("cch130_q30", "cch130_q40"):
                    row[k] = str(2 * int(row[k]) // 3)
            w.writerow(row)


if __name__ == "__main__":
    main()
