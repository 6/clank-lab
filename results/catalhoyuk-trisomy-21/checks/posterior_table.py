"""Compare a regenerated posterior table with the recorded data/rohrlach-posterior.tsv.

usage: python3 posterior_table.py RECORDED REGENERATED
       python3 posterior_table.py --controls RECORDED REGENERATED

The model's floating-point special functions (lgamma, exp, log) can differ in their last
digits between platforms, so the regenerated table is not compared byte for byte. Rows are
matched by sample, so the comparison does not depend on their order. Every recorded sample
must be present once, and nothing else; sample names and autosomal read counts must agree
exactly; every other value must agree within a relative tolerance of 1e-4 (0.01%), with no
absolute floor, so a posterior of 1e-161 is held to the same 0.01% as one of 0.5.

--controls also confirms, on the regenerated table, that last-digit differences seen
between platforms pass (cch109's posterior 1.95495e-167 and cch142's 9.43408e-161 for the
recorded 9.43407e-161, on a GitHub-hosted runner and the fleet's), and that a 1% shift in
each numeric column, a one-read count change, a renamed sample and a missing row fail, and that
a recorded table with a contradictory second row for one sample, or a row missing its last
column, fails too: both tables get data_schema.py's shape checks.
"""
import csv
import sys
from math import isclose

from data_schema import validate

REL_TOL = 1e-4
# Last-digit differences observed between platforms: (sample, column, value).
PLATFORM_DIGITS = [("cch109", "posterior_trisomy21", "1.95495e-167"),
                   ("cch142", "posterior_trisomy21", "9.43408e-161")]


def read_table(path):
    with open(path, newline="") as f:
        return list(csv.reader(f, delimiter="\t"))


def compare(expected, actual):
    """Raise ValueError at the first difference beyond the tolerance."""
    # Both tables get data_schema.py's shape checks: distinct columns, full rows, no empty
    # field and one row per sample, so a duplicate or truncated row fails on either side.
    want = {k[0]: row for k, row in validate(expected, ["sample"], (), "recorded posterior table").items()}
    rows = {k[0]: row for k, row in validate(actual, ["sample"], (), "regenerated posterior table").items()}
    if expected[0] != actual[0]:
        raise ValueError("posterior table header differs")
    header = expected[0]
    if set(rows) != set(want):
        raise ValueError(f"samples differ: missing {sorted(set(want) - set(rows))}, "
                         f"extra {sorted(set(rows) - set(want))}")
    for sample, reference in want.items():
        replay = rows[sample]
        if reference[1] != replay[1]:
            raise ValueError(f"{sample}: autosomal read count differs ({reference[1]} vs {replay[1]})")
        for column, a, b in zip(header[2:], reference[2:], replay[2:], strict=True):
            if not isclose(float(a), float(b), rel_tol=REL_TOL):
                raise ValueError(f"{sample} {column}: expected {a}, got {b}")


def controls(expected, actual):
    header = expected[0]
    index = {s: i for i, s in enumerate(r[0] for r in actual)}

    def edited(sample, column, value):
        table = [list(r) for r in actual]
        table[index[sample]][header.index(column)] = value
        return table

    for sample, column, value in PLATFORM_DIGITS:
        compare(expected, edited(sample, column, value))
        print(f"posterior check accepts {sample}'s platform last digit ({column} {value})")
    row = {r[0]: r for r in expected[1:]}["cch142"]
    failing = [(f"a 1% {column} shift", edited("cch142", column, f"{float(row[header.index(column)]) * 1.01:.8g}"))
               for column in header[2:]]
    failing.append(("a one-read count change", edited("cch142", "autosomal_reads", str(int(row[1]) + 1))))
    failing.append(("a renamed sample", edited("cch142", "sample", "cch999")))
    failing.append(("a missing row", [r for r in actual if r[0] != "cch142"]))
    i = next(j for j, r in enumerate(expected) if r[0] == "cch185")
    recorded = [("a contradictory second cch185 row in the recorded table",
                 expected[:i] + [expected[i][:4] + ["0", expected[i][5]]] + expected[i:]),
                ("a recorded cch185 row missing its last column", expected[:i] + [expected[i][:-1]] + expected[i + 1:])]
    for change, table in failing + [(c, ("recorded", t)) for c, t in recorded]:
        try:
            if isinstance(table, tuple):
                compare(table[1], actual)
            else:
                compare(expected, table)
        except ValueError as error:
            print(f"posterior check rejects {change}: {error}")
        else:
            sys.exit(f"posterior check incorrectly accepts {change}")


def main(argv):
    run_controls = argv[:1] == ["--controls"]
    expected, actual = map(read_table, argv[1:] if run_controls else argv)
    try:
        compare(expected, actual)
    except ValueError as error:
        sys.exit(str(error))
    if run_controls:
        controls(expected, actual)


if __name__ == "__main__":
    main(sys.argv[1:])
