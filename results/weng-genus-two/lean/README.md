# Lean verification

Use [Elan](https://github.com/leanprover/elan) to select the Lean version in
[lean-toolchain](lean-toolchain). The Lake manifest pins Mathlib and its
transitive dependencies. Run the following in this directory.

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the theorem for a smooth, proper,
geometrically connected genus-two curve over a finite field of any prime-power
order `q`, and any positive rank `n`. It concludes that clearing the two poles
from the Weng zeta produces a degree-four numerator whose complex zeros have
modulus `1 / sqrt(q^n)`. The genus-two condition is expressed using the
degree of the curve's Artin numerator. The build checks that the theorem's
axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

The statement takes four explicit hypotheses.

- `HasseWeilForGenusTwo` supplies the integral reciprocal Artin quartic,
  the absolute values of its roots, and positivity of its value at one from
  the Jacobian order formula. [Weng–Zagier, §1, equations (5)–(6)](https://doi.org/10.1073/pnas.1912501117)
- `CanonicalPencilForGenusTwo` supplies point injections over the base
  field and its quadratic extension into two copies of the projective line.
  The canonical degree-two map supplies the fibers of size at most two.
  [Hartshorne, IV §5, Proposition 5.2 and Corollary 5.3](https://doi.org/10.1007/978-1-4757-3849-0)
- `PublishedWengShape` supplies polynomiality, the degree bound,
  reciprocity, the pole value, and positivity of the constant coefficient
  for the pole-cleared Weng zeta at ranks two and higher. Its
  degree and coefficient identities are stated in
  [QuarticExtraction.lean](QuarticExtraction.lean).
  [Weng–Zagier, §1 and §7, equation (26)](https://doi.org/10.1073/pnas.1912501117)
- `FiniteArithmetic.checks = true` supplies the acceptance of the exact
  executable check described below.

## Finite replay

[FiniteArithmetic.lean](FiniteArithmetic.lean) constructs all prime-power
orders below 64 and enumerates every integer Artin coefficient pair in its
proved Weil envelope for each order. For each candidate it checks positivity of
the preceding mass and the four circle inequalities in ranks two through
twelve. Its theorem `finite_arithmetic` proves that acceptance gives the
same inequalities for the rational coefficients used in the proof.

```sh
lake env lean --run finite/Replay.lean --all
```

The all-field replay tests the numerical and corruption controls, then prints
one `OK` line per accepted field. Expect exit status zero and 26 rows covering
43,492 coefficient pairs, or 478,412 rank and coefficient-pair checks.
Every candidate uses exact rational arithmetic. The command evaluates the
checker with Lean's executable runtime. The Lean kernel checks the proof
of checker soundness and the theorem with `checks = true` as an explicit
hypothesis.

The field order can also be supplied directly. The two controls can be run
separately. The corruption control prints a rejection and exits with status 1.

```sh
lake env lean --run finite/Replay.lean 61
lake env lean --run finite/Replay.lean --control
lake env lean --run finite/Replay.lean --corrupt-control
```
