# Lean formalization

A Lake package pinned to Lean 4.34.0 and Mathlib (revision in `lakefile.toml` and `lake-manifest.json`). `lake build` compiles every proof and checks with `#guard_msgs` that each statement in `Challenge.lean` uses only `propext`, `Classical.choice` and `Quot.sound`. The proof files contain no `sorry`, `axiom`, `native_decide` or `implemented_by`.

```sh
lake exe cache get
lake build
```

## Modules

| File | Contents |
| --- | --- |
| `Separation.lean` | The solution condition `Sol`, the hard family `graph x k`, adaptive read trees `Probes`, attempts `Attempt` and their `success`, Lemmas 1 to 3 (`solution_exists`, `transfers`, `Attempt.protect`), Theorem 1 (`Attempt.average`), the stage construction and Theorem 2 (`exponential`), and Proposition 1 (`trial`, `matching`). It also contains a weaker bound for reductions to targets that may have no solution (`budget`, `low_success`, `deterministic`), which the paper does not use. |
| `Ambiguity.lean` | The solution count of the hard family (`level`) and the general stage construction `Prefix.diagonal` used by `Pack.lean`. It also contains bounds for targets with a bounded odd number of solutions, which the paper does not use. |
| `Advice.lean` | Views (`Batch.View`), the miss count and its two estimates (`Batch.half`, `Batch.tail`), and Theorem 3 (`Batch.simultaneous`). |
| `Pack.lean` | The tables of one width packed into one block (`Batch.encode`, `Batch.extract`), advice programs (`Batch.Program`), the diagonalization (`Batch.common`, Theorem 4(i)) and the hard input for each advice string (`Batch.Program.small`, Theorem 4(ii)), behind Connecting step 2. |
| `Challenge.lean` | Each statement of the paper restated with the library's definitions, with axiom checks. |

## Conventions

Lean's width index `b` is the paper's: block `b` has `2^(b+1)` vertices and `size b = 2^b - 1` matched pairs. A row is `(predecessor, successor)`, and `none` is the start. The hard family ranges over `Ω n`, pairs of permutations of `Fin (n+1)` and `Fin n`; `mass` counts the elements satisfying a predicate, so probability bounds appear multiplied out, without division. An `Attempt` has one fixed random tape; a `Machine` or `Program` has a finite uniform tape set `Fin (coins+1)` at each width.

## Independent kernel check

An earlier version of these proofs stored the four query bounds of an attempt as separate fields. This version groups the same four propositions in `Attempt.costs`.

For the earlier version, `lean4export` and the independent kernel `nanoda` checked the dependency closures of the main theorems. They covered 9,536 declarations for `Separation.lean` and 9,062 for `Ambiguity.lean`, `Advice.lean` and `Pack.lean`, with only the three standard axioms. Both Lean and `nanoda` rejected a deliberately incorrect proof. The commands above check the current version in Lean.
