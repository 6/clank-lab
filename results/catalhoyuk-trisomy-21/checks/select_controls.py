"""Apply the frozen batch and depth matching rule to the ENA project TSV."""
import csv
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

CASE = "cch130"
FLOWCELLS = ("H3YGVDSXY", "HYLNNDSXX")


def select(path):
    with path.open() as stream:
        by_sample = defaultdict(list)
        for row in csv.DictReader(stream, delimiter="\t"):
            if (row["library_strategy"], row["library_source"], row["instrument_model"],
                    row["library_layout"]) == ("WGS", "GENOMIC", "Illumina NovaSeq 6000", "SINGLE"):
                by_sample[row["sample_accession"]].append(row)

    candidates = {}
    for accession, rows in by_sample.items():
        fastq = {fc: sorted({r["run_accession"] for r in rows
                             if "FASTQ" in r["submitted_format"] and fc in r["submitted_ftp"]})
                 for fc in FLOWCELLS}
        if not all(fastq.values()):
            continue
        bams = []
        for r in rows:
            files = zip(*(r[k].split(";") for k in
                          ("submitted_ftp", "submitted_format", "submitted_bytes", "submitted_md5")),
                        strict=True)
            for url, form, size, md5 in files:
                if form == "BAM" and "merged" in url.lower() and url.endswith("hs37d5.cons.90perc.bam"):
                    bams.append((r, url, size, md5))
        if len(bams) != 1:
            continue
        r, url, size, md5 = bams[0]
        alias = r["sample_alias"]
        if alias in candidates:
            raise ValueError(f"ambiguous eligible sample alias {alias}")
        runs = ";".join(run for fc in FLOWCELLS for run in fastq[fc])
        candidates[alias] = (int(r["read_count"]),
                             (alias, accession, r["run_accession"], size, md5, "https://" + url, runs))

    case_depth = candidates[CASE][0]

    def distance(alias):
        # max(depth/case, case/depth) orders positive depths by absolute log ratio.
        depth = candidates[alias][0]
        return Fraction(max(depth, case_depth), min(depth, case_depth)), alias

    controls = sorted((alias for alias in candidates if alias != CASE), key=distance)[:4]
    if len(controls) != 4:
        raise ValueError("insufficient eligible controls")
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(("sample", "biosample", "bam_run", "bam_bytes", "bam_md5", "bam_url",
                  "overlapping_fastq_runs"))
    out.writerows(candidates[alias][1] for alias in (CASE, *controls))


if __name__ == "__main__":
    select(Path(sys.argv[1]))
