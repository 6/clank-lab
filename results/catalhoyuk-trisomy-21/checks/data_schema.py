"""Check the shape of every TSV in ../data before anything reads it.

usage: python3 data_schema.py DATA_DIR              check every data/*.tsv
       python3 data_schema.py --controls DATA_DIR   and confirm that corrupted copies fail

Every TSV in the data folder must be listed in SCHEMA below with its key columns; an unlisted
file fails. In each: the header's column names are distinct and include the key; every row has
exactly the header's number of fields; no field is empty unless its column is listed as optional;
and no two rows share a key, so a second, contradictory row for the same individual or window
fails rather than overwriting or shadowing the first. posterior_table.py applies the same
validate() to both the recorded and the regenerated posterior table.
"""
import csv
import sys
from pathlib import Path

# file: (key columns, columns that may be empty)
SCHEMA = {
    "aadr-ranges.tsv": (["sample", "start"], []),
    "aadr.tsv": (["sample", "chrom"], []),
    "bam-windows.tsv": (["chrom", "start"], []),
    "batch-aadr-ranges.tsv": (["sample", "start"], []),
    "batch-aadr.tsv": (["sample", "chrom"], []),
    "batch-membership.tsv": (["sample"], ["flowcells"]),  # individuals without raw reads on a flow cell
    "batch-windows.tsv": (["chrom", "start"], []),
    "batch.tsv": (["sample"], []),
    "damage-counts-cch158.tsv": (["sample", "group"], []),
    "damage-counts.tsv": (["sample", "group"], []),
    "damage-sensitivity.tsv": (["sample", "group", "controls"], []),
    "dosage.tsv": (["sample", "chrom"], []),
    "ena-inputs.tsv": (["sample"], []),
    "flowcells-cch158.tsv": (["sample", "flowcell", "chrom"], []),
    "flowcells.tsv": (["sample", "flowcell", "chrom"], []),
    "gc-sensitivity.tsv": (["sample", "minimum_mean_map"], []),
    "index-counts.tsv": (["run"], []),
    "index-shares.tsv": (["sample"], []),
    "library-clusters.tsv": ([], []),  # one row
    "library-discordance.tsv": (["region", "comparison"], []),
    "panel-bounds.tsv": (["sample"], []),
    "reference.tsv": (["chrom", "start"], []),
    "rohrlach-posterior.tsv": (["sample"], []),
    "rohrlach-validation.tsv": (["quantity"], []),
    "strata.tsv": (["case", "stratum"], []),
    "structure.tsv": (["case", "quantity"], []),
    "within-flowcell.tsv": (["flowcell", "sample"], []),
}


def read(path):
    with open(path, newline="") as f:
        return list(csv.reader(f, delimiter="\t"))


def validate(rows, key, optional=(), name="table"):
    """Raise ValueError if the table's shape is wrong; return its rows keyed by the key columns."""
    if not rows:
        raise ValueError(f"{name}: empty")
    header = rows[0]
    if len(set(header)) != len(header) or not set(key) <= set(header):
        raise ValueError(f"{name}: header {header} repeats a column or lacks the key {key}")
    at = [header.index(c) for c in key]
    nullable = {header.index(c) for c in optional}
    keyed = {}
    for line, row in enumerate(rows[1:], start=2):
        if len(row) != len(header):
            raise ValueError(f"{name} line {line}: {len(row)} fields, the header has {len(header)}")
        empty = [header[i] for i, x in enumerate(row) if x == "" and i not in nullable]
        if empty:
            raise ValueError(f"{name} line {line}: empty {', '.join(empty)}")
        k = tuple(row[i] for i in at)
        if k in keyed:
            raise ValueError(f"{name} line {line}: a second row for {dict(zip(key, k))}")
        keyed[k] = row
    if not key and len(rows) != 2:
        raise ValueError(f"{name}: {len(rows) - 1} rows, one expected")
    return keyed


def check(data):
    found = sorted(p.name for p in Path(data).glob("*.tsv"))
    unlisted = [n for n in found if n not in SCHEMA]
    absent = [n for n in SCHEMA if n not in found]
    if unlisted or absent:
        raise ValueError(f"data TSVs unlisted in SCHEMA: {unlisted}; listed but absent: {absent}")
    for n in found:
        key, optional = SCHEMA[n]
        validate(read(Path(data) / n), key, optional, n)
    return len(found)


def controls(data):
    """Corrupted copies of the recorded posterior table, each of which must fail."""
    rows = read(Path(data) / "rohrlach-posterior.tsv")
    i = next(j for j, r in enumerate(rows) if r[0] == "cch185")
    contradictory = rows[:i] + [rows[i][:4] + ["0", rows[i][5]]] + rows[i:]
    short = rows[:i] + [rows[i][:-1]] + rows[i + 1:]
    blank = rows[:i] + [rows[i][:4] + [""] + rows[i][5:]] + rows[i + 1:]
    renamed = [["sample", "sample"] + rows[0][2:]] + rows[1:]
    for change, table in (("a contradictory second cch185 row before the first", contradictory),
                          ("a cch185 row missing its last column", short),
                          ("a cch185 row with an empty posterior", blank),
                          ("a header repeating a column", renamed)):
        try:
            validate(table, ["sample"], (), "rohrlach-posterior.tsv")
        except ValueError as error:
            print(f"data schema rejects {change}: {error}")
        else:
            sys.exit(f"data schema accepts {change}")


def main(argv):
    run_controls = argv[:1] == ["--controls"]
    data = argv[1] if run_controls else argv[0]
    try:
        n = check(data)
    except ValueError as error:
        sys.exit(str(error))
    print(f"data schema: all {n} TSVs have distinct columns, full rows, no unexpected empty field and unique keys")
    if run_controls:
        controls(data)


if __name__ == "__main__":
    main(sys.argv[1:])
