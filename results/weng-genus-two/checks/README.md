# Reproduce the finite checks

Run the complete replay with Python 3.10 or later. The checker uses the Python
standard library. From the directory containing this bundle, run

```sh
python3 -B checks/verify.py --full
```

From another directory, give Python the path to `checks/verify.py`. The default
is `--full`. The `--quick` option checks fields of sizes 2, 3 and 4, runs
selected literal curve controls and exercises the rejection tests. The full
check also runs the rank-12 curve controls over $\mathbb F_{61}$.

## What is checked

The two certificates cover ranks [2–3](../data/low-rank.json) and
[4–12](../data/finite.json) for all 26 prime powers $q<64$. Each covers
43,492 triples $(q,u,v)$ allowed by the Weil bounds, the degree-two map to
$\mathbb P^1$ and positivity of the Jacobian order. Each input gives the
classical quartic $1+uT+vT^2+quT^3+q^2T^4$. The enumeration includes
supersingular curves and permits pairs beyond those realized by curves.

For each rank $n$, both programs compute the coefficients $a,b$ of the
normalized quartic in rank $n$. With $Q=q^n$, the substitution
$z=T^{-1}+QT$ gives the quadratic $z^2+az+b-2Q$. The four margins recorded in
order are $a^2-4b+8Q$, $16Q-a^2$, $b+2Q$ and $(b+2Q)^2-4Qa^2$.
Their nonnegativity puts both quadratic roots in
$[-2\sqrt Q,2\sqrt Q]$. Each field record contains the input count and a
digest of its lexicographic `u,v` lines. Each rank entry gives the exact
minimum of each margin and the first pair attaining it.

Each released margin's `value` contains two arrays of integer digits in
base $10^9$, the numerator followed by the denominator. The most significant
digit comes first. Each digit is at least zero and smaller than $10^9$,
and leading zero digits are disallowed. The single digit `[0]` represents
zero. Fractions are reduced and have positive denominators. For example,
`[[1,234567890],[7]]` represents $1234567890/7$.

The verification program converts every margin to the original decimal
rational string, using `"a/b"` for a nonintegral margin and `"a"` for an
integer. It preserves all field, rank and witness records. The resulting
ASCII JSON uses compact separators and a final newline. The program checks
its SHA-256 against the approved certificate digest for each rank range,
then requires both replays to reproduce those bytes in full mode.

The individual checkers accept either the released certificate or decimal
rational JSON produced by a replay. For example, from the bundle root run

```sh
python3 -B checks/finite/replay.py --check data/finite.json
python3 -B checks/independent/check.py --certificate data/finite.json
python3 -B checks/low-rank/replay.py --certificate data/low-rank.json
python3 -B checks/independent/check.py --first-rank 2 --last-rank 3 --certificate data/low-rank.json
```

The [ranks 4–12 producer](finite/replay.py) computes unweighted
composition sums and sums weighted by the first or last part.
It builds polynomials in $u,v$ for the first three numerator coefficients,
then evaluates those polynomials at every input pair. The
[ranks 2–3 producer](low-rank/replay.py) evaluates the closed mass and
coefficient formulas directly using exact fractions.

The [independent replay](independent/check.py) computes composition weights
by their final part at each input. When it marks a cut in the completed
zeta formula, the factor for the link at the cut cancels. The two smaller
composition sums give separate factors that can be expanded through degree
two. Multiplying the resulting series by $(1-T)(1-QT)$ recovers the first
three numerator coefficients. The checker clears denominators and uses
integer arithmetic before recovering the exact normalized coefficients
and comparing minima.

## Curve controls and rejection tests

The [curve controls for ranks 5 and 12](finite/controls.py) count points
over the field and its quadratic extension, then evaluate the completed
zeta formula by summing literal ordered compositions and interpolate the
quartic. The [controls for ranks 2 and 3](low-rank/controls.py) compare the
closed formulas with literal composition sums in the reciprocal basis.
At $q=3$, the curve gives $(u,v)=(2,6)$, and the rank-two quartic is
$1+(14/3)T+18T^2+42T^3+81T^4$. At $q=61$, the curve $y^2=x^5-x$ has
62 and 3478 points over the field and its quadratic extension.

The entry point makes all corruptions in a temporary directory. It checks
that both replays reject changed margins, missing fields and a numerator
with a leading zero limb with exit status 1. The independent replay also
rejects a forged input cover.
It also flips the sign of a link factor in the independent
recurrence and checks that the rank-five control over $\mathbb F_3$
rejects the resulting coefficients. It then changes the producer's
enumeration to omit the realized pair $(2,6)$ and checks that the unchanged
independent replay rejects the regenerated field record.

These rejection tests cover the following changes. Reversing the sign of an
adjacent denominator changes the rank-five coefficient triple computed for
the curve over $\mathbb F_3$. Removing the pair $(2,6)$ changes the count for
$q=3$ from 59 to 58. The certificate comparisons also detect removal of the
pair $(-3,5)$ at $q=2$, omission of the field $q=2$ or $q=4$, addition of one
to the first minimum at $(q,n)=(2,4)$, and replacement of the first minimum by
zero at $(q,n)=(2,3)$. The executable Lean comparison
(`lake env lean --run finite/Replay.lean --corrupt-control`) rejects
substitution of 13 for the rank-two coefficient $14/3$ over $\mathbb F_3$.

The certificates cover 478,412 rank and pair cases. The paper proves rank
two directly for every field, so 434,920 of them, ranks three through
twelve, are needed for the proof.

## The example in the figure

The curve $y^2=x^5+x^2+1$ over the field of three elements has 6 points over the base field and 18 over its quadratic extension. Its normalized numerator coefficients in ascending degree are $(1,2,6,6,9)$ in rank one, $(1,14/3,18,42,81)$ in rank two, and $(1,610/99,1938/55,1830/11,729)$ in rank three. To plot the reciprocal zeros in rank $n$, put $Q=3^n$ and take $a,b$ as the coefficients of degrees one and two. First solve $x^2+ax+b-2Q=0$. Each solution gives the two points $(x\pm i\sqrt{4Q-x^2})/2$ drawn in the figure.

## Further credits

- The polynomial producer uses the mass and coefficient expressions
  in equations (7) and (9) and Theorems 11 and 12 of Shi's preprint.
  [Zhan Shi, arXiv:2511.06729v1](https://arxiv.org/abs/2511.06729v1)
- The independent replay derives its recurrence from the composition
  weights of Theorem 7.2 of Mozgovoy and Reineke, whose individual factors
  $b_r$ are defined in their equation (2.3). Equation (25) of Weng and
  Zagier restates the completed zeta expression, which supplies the
  formula for the literal interpolation controls.
  [Mozgovoy and Reineke](https://doi.org/10.5802/jep.6),
  [Weng and Zagier](https://doi.org/10.1073/pnas.1912501117)
