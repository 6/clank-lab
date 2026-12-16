# Checking the estimates

Run `python3 -B checks/replay.py` from the result folder with assertions enabled.
For each reported integer N in millionths, both programs check that a
million times the exact partial sum lies in (N − 1, N].
One splits off the last axis in the multinomial sum. The other uses a
recurrence obtained by differentiating the fifth power of a series.
They share the analytic tail estimate proved in the paper and in Lean.
The replay reads both rows of the table from the TeX file. Decreasing
either ceiling in `five.json` by one makes both programs reject it.
Decreasing the displayed M partial sum by one millionth in a copy of
the paper makes the table comparison fail. To test a copy, give its
path as the argument to `python3 -B checks/replay.py`.
The square test compares walk and arrow coefficients through degree ten.
It illustrates the representation on one graph.

## Which correlation bound enters the comparison?

The appendix proves the upper bound on each pairing from
[Fernández, Fröhlich and Sokal (1992)](https://webspace.science.uu.nl/~ferna107/papers/root.pdf)
(FFS), Theorem 12.2, (12.13), directly for circle spins. It bounds the
energy change at one visit. We then differentiate the weight of one
completed walk. This argument uses neither the Aizenman–Graham
inequality (12.33), which FFS establish only for the Griffiths–Simon
class, nor Theorem 6.17 of [Bauerschmidt’s notes](https://cims.nyu.edu/~bauerschmidt/teaching/math253x/spin.pdf).

## Further credits

Michael Aizenman, Aizenman with David Barsky and Roberto Fernández,
and Hugo Duminil-Copin with Vincent Tassion proved scalar precedents
for sharpness. Jürg Fröhlich linked the use of the infrared bound to
absence of long-range order in the remark after (12) of
IHES P/81/41 ([published in 1982](https://doi.org/10.1016/0550-3213(82)90088-8)).
Discussing magnetization defined by a vanishing
field, FFS (§13.2, p. 282) write “We shall implicitly assume for our
models that no such intermediate regime exists”. They left open the
exclusion of this regime for plane rotators. The paper here uses
aligned boundary conditions and proves the threshold equality directly.

The formal proofs use Lean and Mathlib. The separate kernel check uses
[lean4export](https://github.com/leanprover/lean4export) and
[nanoda](https://github.com/ammkrn/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840).
