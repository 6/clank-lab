# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the paper's results with Mathlib's definitions and lists the axioms they use. The proof itself is in [Clean.lean](Clean.lean) and the `Clean` folder.

- `Challenge.extension` is Theorem 1.
- `Challenge.lifting` is Lemma 5, proved in [Clean/Lift.lean](Clean/Lift.lean).
- `Challenge.transpose` is Proposition 2, proved in [Clean/Dual.lean](Clean/Dual.lean), [Clean/Divisible.lean](Clean/Divisible.lean) and [Clean/Local.lean](Clean/Local.lean).
- `Challenge.counterexample` is Corollaries 3 and 4, using [Clean/Shifts.lean](Clean/Shifts.lean). It rules out stable range one for right and left generating pairs, and for reductions to a unit.
- [Clean/Embedding.lean](Clean/Embedding.lean) and [Clean/Tower.lean](Clean/Tower.lean) give the embedding by right multiplication and the direct limit.

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The two remarks in Appendix A of the paper are not formalized, and no proof uses them.
