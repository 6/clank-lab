"""Compare independently computed integer factors with Sugawara 2026 Table 1.

Key: concatenated multiplicities over two. Value: (Z/2, Z/4, Z/8)
multiplicities transcribed from the typeset PDF, arXiv:2512.01371v2 p. 8.
"""
import argparse
import json


REFERENCE = {
    "8": (0, 0, 0),
    "7": (0, 0, 0),
    "36": (0, 4, 0),
    "6": (0, 4, 1),
    "3333334": (2, 0, 4),
    "33344": (4, 0, 2),
    "3335": (0, 0, 6),
    "45": (2, 0, 4),
    "33333333": (0, 0, 7),
    "333334": (2, 0, 5),
    "3344": (4, 0, 3),
    "335": (0, 0, 7),
    "3333333": (0, 0, 8),
    "33334": (2, 0, 6),
    "344": (4, 0, 4),
    "35": (0, 0, 8),
    "333333": (0, 0, 9),
    "3334": (2, 0, 7),
    "44": (4, 0, 5),
    "5": (0, 0, 9),
    "33333": (0, 0, 10),
    "334": (2, 0, 8),
    "3333": (0, 0, 11),
    "34": (2, 0, 9),
    "333": (0, 0, 12),
    "4": (2, 0, 10),
    "33": (0, 0, 13),
    "3": (0, 0, 14),
    "": (0, 0, 15),
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("logs", nargs="+", type=argparse.FileType())
    args = parser.parse_args()
    covered = set()
    for file in args.logs:
        for line in file:
            row = json.loads(line)
            if row["n"] != 8:
                continue
            counts = row["multiplicities"]
            key = "".join(str(m) * counts.get(str(m), 0) for m in range(3, 9))
            torsion = row["torsion"]
            if any(d not in ("2", "4", "8") for d in torsion):
                parser.exit(1, f"{row['name']}: unexpected invariant factor\n")
            data = tuple(torsion.get(str(d), 0) for d in (2, 4, 8))
            if key not in REFERENCE or data != REFERENCE[key]:
                parser.exit(1, f"{row['name']}: computed {data}, reference {REFERENCE.get(key)}\n")
            covered.add(key)
    missing = sorted(set(REFERENCE) - covered)
    if missing:
        parser.exit(1, f"Missing {len(missing)} Table 1 rows: {missing}\n")
    print(f"Computed from explicit realizations and matched all {len(REFERENCE)} published Table 1 rows.")


if __name__ == "__main__":
    main()
