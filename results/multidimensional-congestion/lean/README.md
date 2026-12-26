# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the paper's results with Mathlib's definitions, tests the definitions on small examples and lists the axioms used.

| Paper | Lean |
| --- | --- |
| Theorem 1(a) | `Challenge.pres_unweighted` |
| Theorem 1(b) | `Challenge.pres_weighted` |
| Theorem 1(c) | `Challenge.perc_bounds` |
| Corollary 2 | `Challenge.linear_growth` |
| Corollary 3 | `Challenge.perc_limit` |
| Observation 4 | `Challenge.upper_bounds` |

The proof is in the `Congestion` folder.

| Step | File |
| --- | --- |
| The game, and the reduction to one resource and to explicit games | [Game.lean](Congestion/Game.lean) |
| Costs in terms of the loads of the clusters | [Loads.lean](Congestion/Loads.lean) |
| Upper bound in (a) | [UnitAxes.lean](Congestion/UnitAxes.lean), [UnitLift.lean](Congestion/UnitLift.lean) |
| Upper bound in (b) | [WeightedUpper.lean](Congestion/WeightedUpper.lean) |
| Upper bound in (c) | [PerceivedAxes.lean](Congestion/PerceivedAxes.lean), [PerceivedLift.lean](Congestion/PerceivedLift.lean) |
| Games for (a) and (c) | [CyclicLower.lean](Congestion/CyclicLower.lean) |
| Games for (b) | [WeightedLower.lean](Congestion/WeightedLower.lean) |
| The theorem and the limit | [Result.lean](Congestion/Result.lean) |

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
