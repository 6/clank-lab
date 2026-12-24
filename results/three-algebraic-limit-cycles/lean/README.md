# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) defines a polynomial system, its degree, a limit cycle and an algebraic limit cycle, writes out the example, and states the results.

- `Challenge.three_algebraic_limit_cycles` is Theorem 1.
- `Challenge.cubic_bound_fails` and `Challenge.formula_fails` are parts (i) and (ii) of Corollary 2.
- `Challenge.singular_points` is Lemma 3.
- `Challenge.identities` is Lemma 4.
- `AlgebraicLimitCycles.oval_criterion` is Lemma 5, stated in [LimitCycles/Statements.lean](LimitCycles/Statements.lean) and proved in [LimitCycles/Oval.lean](LimitCycles/Oval.lean). Its hypotheses on the region are the fields of `OvalData`.
- `Challenge.regions` is Lemma 6. The files `LimitCycles/Cert1.lean`, `Cert1b.lean`, `Cert2.lean` and `Cert3.lean` hold the exact certificates.

[LimitCycles/Flow.lean](LimitCycles/Flow.lean) has the facts about solutions that the proof uses, and [LimitCycles/Polynomials.lean](LimitCycles/Polynomials.lean) has the degrees and the irreducibility.

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
