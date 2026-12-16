"""Check the two rows in the TeX source against the frozen return certificate."""
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
import five_square
import five_check
import five_recurrence


def check_table(source):
    cert = HERE / "five.json"
    five_check.check(cert)
    five_recurrence.check(cert)
    data = json.loads(cert.read_text())
    # The prose proof bounds r_5(j) by (2/5) j^(-5/2) beyond the cutoff.
    # Integrating twice this coefficient times t^(-3/2) costs 8/(5 sqrt n).
    n = data["last_index"]
    if isqrt(n)**2 != n:
        raise ValueError("cutoff must be a square")
    tail = Fraction(8, 5 * isqrt(n))
    expected = {name: (Fraction(data[f"partial_{name}_ceiling_millionths"], 10**6), bound)
                for name, bound in (("g", tail / (2*n)), ("M", tail))}
    rows = re.findall(r"^\$(g|M)\$ *& \$(\d+\.\d{6})\$ & \$(\d+\.\d{6})\$ *\\\\$",
                      source.read_text(), re.MULTILINE)
    if len(rows) != 2 or {row[0] for row in rows} != expected.keys():
        raise ValueError("expected one g row and one M row")
    for name, partial, remainder in rows:
        if (Fraction(partial), Fraction(remainder)) != expected[name]:
            raise ValueError(f"paper row {name} disagrees with certificate or integral bound")
    print("paper table OK")


if __name__ == "__main__":
    check_table(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / "paper/paper.tex")
    five_square.check()
