#!/usr/bin/env python3
"""Check the two frozen curve controls using literal Weng–Zagier interpolation."""

import runpy
from fractions import Fraction
from pathlib import Path

from replay import coefficients, inputs


def require(condition, message):
    if not condition:
        raise SystemExit(f"REJECT {message}")


def control(q, u, v, rank, interpolate):
    require((u, v) in inputs(q), f"curve input omitted at q={q}")
    n, a, b, preceding_mass, mass = coefficients(q, u, v)[rank - 2]
    raw = interpolate(q, u, v, n)
    require(raw == (preceding_mass, a * preceding_mass, b * preceding_mass), f"literal interpolation differs at q={q}")
    Q = q**n
    literal_mass = ((1 + Q * Q) * raw[0] + (1 + Q) * raw[1] + raw[2]) / (Q - 1)
    require(literal_mass == mass, f"literal mass differs at q={q}")
    print(f"q={q} n={n} u={u} v={v} preceding_mass={preceding_mass} mass={mass} a={a} b={b}")
    return a, b, mass


def main():
    independent = runpy.run_path(str(Path(__file__).resolve().parents[1] / "independent" / "check.py"))
    interpolate = independent["interpolate_control"]
    curve = independent["curve_61_input"]()
    require(curve == (62, 3478, 0, -122), "historical point counts differ at q=61")
    control(61, curve[2], curve[3], 3, interpolate)
    a, b, mass = control(3, 2, 6, 2, interpolate)
    require((1, a, b, 9 * a, 81) == (1, Fraction(14, 3), 18, 42, 81), "historical quartic differs at q=3")
    require(mass == 220 and 3 * mass == 660, "historical masses differ at q=3")


if __name__ == "__main__":
    main()
