"""Compare plumbing and incidence torsion, then check the published eight-line table."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryFile

from arrangements import cases
from compare import compute
from eight_grid import fixture


def main():
    known = cases()
    names = ["A3", "B3", "deleted-B3", "dual-Hesse", "Hesse-12", "MacLane",
             "n8-sixfold-triple", "n8-sixfold-ordinary", "n8-six-triples-one-quadruple"]
    for family, first in [("generic", 2), ("pencil", 2), ("near-pencil", 3)]:
        names.extend(f"{family}-{n}" for n in range(first, 13))
    arrangements = {name: known[name] for name in names}
    arrangements.update(fixture(5, 4))
    realized = set()
    with TemporaryFile(mode="w+") as records:
        for name, lines in arrangements.items():
            row = compute(name, lines, None)
            realized.add(row["lines_sha256"])
            if name == "A3" and (row["free_rank"], row["torsion"]) != (19, {2: 2}):
                raise ValueError("The six-line braid arrangement has unexpected homology")
            records.write(json.dumps(row) + "\n")
        records.seek(0)
        table = Path(__file__).with_name("table_check.py")
        subprocess.run([sys.executable, str(table), "-"], stdin=records, check=True)
    if len(realized) != 63:
        raise ValueError(f"Expected 63 distinct coordinate fixtures, found {len(realized)}")
    print(f"Both presentations agree on {len(realized)} coordinate fixtures.")


if __name__ == "__main__":
    main()
