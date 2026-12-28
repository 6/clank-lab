# How to read the formalization

[Theorem 1](../paper/paper.pdf) concerns the edge equations with zero-time cycles allowed.
The build checks all three statements with Lean 4.34.0 and Mathlib. From this folder run

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the theorem as `Routing.unbounded`.
The only hypothesis on the requested factor `K` is `0 < K`. The network
and the comparison time `H` are outputs. The file checks that the two
predicates below agree by definition with the ones used in
[`Traffic.eternal`](Eternal.lean). The predicate `Routing.continuingOn` fixes the curves and labels of one witness. The file also checks the rule for appending an
arc to a walk, the exit time on an empty arc and the axiom list
(`propext`, `Classical.choice`, `Quot.sound`).

| Paper | Lean |
| --- | --- |
| Network | [`Traffic.Network`](Reduction.lean) indexes vertices and arcs separately. Different arcs may have the same endpoints. Only individual delays have a sign condition. |
| Service | `Routing.queues` gives a lower envelope by a bound for every earlier time and equality at some earlier or equal time. `Routing.exitTime` adds travel and waiting time. |
| Equilibrium in cumulative form | `Routing.continuing` gives the balances for all times and the label and arc conditions for all ranks. [`Network.Reaches`](Reduction.lean) builds a finite walk from the source. Both attainment and minimality are required. Only the two sink normalizations have upper cutoff one. |
| Feasible static flow and strict comparison | `Routing.benchmark` states the capacity, rate and balance constraints and the inequality on the total cost. The bound on the product of `K` and `H` occurs separately in the theorem. |

## A route through the proof

1. [Reduction](Reduction.lean) defines profiles, phases, road inequalities and the three estimates on a single list of changes. [RoadDual](RoadDual.lean) proves the alternative by finite linear elimination. [Realization](Realization.lean) constructs the initial equilibrium from phases.
2. [NearTests](NearTests.lean) bounds price changes at the raised position and at later positions. [JointPlan](JointPlan.lean) makes the estimates and the bound on lost potential increase hold together. [RefineChoice](RefineChoice.lean) turns the parameters into the finite grid used by [Unbounded](Unbounded.lean).
3. [RankFlow](RankFlow.lean) extracts the initial mass coordinates. [RankStep](RankStep.lean) advances the flow by one packet. [RankLimit](RankLimit.lean) and [RankClosed](RankClosed.lean) take the limit and preserve the required inequalities. [RankFuture](RankFuture.lean), [RankJoin](RankJoin.lean) and [RankPhysical](RankPhysical.lean) continue past one, join the pieces and recover physical time curves. [Horizon](Horizon.lean) assembles these implications. [Eternal](Eternal.lean) supplies their proofs.
4. [Rates](Rates.lean) proves Lemma 2 as `Routing.rates`. For the given curves and labels it produces entrance and exit rates. In `Routing.edgeRates` the rates integrate to the curves, service holds pointwise and the queue derivative holds almost everywhere. In `Routing.equilibrium` the balances hold almost everywhere and the earliest arrival rule holds for every departure rank, even at a flat label.
5. [Repetition](Repetition.lean) turns the static comparison into a coordinated schedule. `Routing.faster` supplies a finish strictly before the comparison time. Each occurrence of an arc in a walk counts against its capacity.
6. [Ratio](Ratio.lean) proves Corollary 3 as `Routing.ratio`. In `Routing.coordinated` the source rate may vary up to the departure limit. `Routing.optimum` takes the infimum of the corresponding finish times. The proof exhibits a feasible finish, proves that the infimum is positive and compares the two times.

All three statements check the same axiom list. The proof leaves open
the case of positive total free travel time around every cycle.
