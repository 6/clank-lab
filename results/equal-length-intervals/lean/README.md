# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

`Challenge.lean` contains every definition that the statements need, written
out from Mathlib, and proves that they agree with the definitions used in the
other files.

| Paper | Lean, in `Challenge.lean` |
|---|---|
| Theorem 1(a) | `UnitIntervals.below_two` |
| Theorem 1(b) | `UnitIntervals.lower_bound` |
| Theorem 2(a) | `UnitIntervals.approximation` |
| Theorem 2(b) | `UnitIntervals.ratio_distinct` |
| Proposition 3(a) | `UnitIntervals.ratio_together` |
| Proposition 3(b) | `UnitIntervals.ratio_stop` |
| Proposition 3(c) | `UnitIntervals.ratio_together_stop` |
| The bounds for $R$ after Theorem 1 | `UnitIntervals.ratio_bounds` |

A job is a pair of real numbers, its release time and its weight. `Input h`
says that the list `h` is in order of release and has nonnegative entries.
Jobs have length 1. `Schedule h I` says that the jobs with indices in `I` are
released at least one unit apart.

An `Algorithm` answers, for each list of jobs released so far, whether to start
the last one. `Completes A h i` says that job `i` is started and no other job is
started before it ends. The input stops at the last job of `h`, and a job still
running then is completed.

`Competitive P c` asks for one probability space and one random algorithm. For
every list `h` the event that the algorithm starts the last job of `h` is
measurable. On every input in `P`, `c` times the expected value is at least the
weight of every schedule. The random algorithm is chosen before the input. The
input cannot depend on the random choice. Lean gives an empty set the infimum
0, but `below_two` shows that the set in `ratio` is not empty, and
`lower_bound` that it is bounded below.

`StopCompetitive` is the same for algorithms that may also stop the running job
without starting another. Such an algorithm also gives, for each list `g` of
jobs released so far, the time `S g` at which the running job is stopped if no
further job is released by then. A time that has passed means at once. For
each `g` the time is a measurable function of the random choice.

`TogetherCompetitive` is the same for algorithms that see all jobs with the
same release time together. Such an algorithm receives the list `seen h t` of
all jobs released up to the current time `t`. It answers with the index of a
job released at time `t`, which it starts, or with `none`.
`TogetherStopCompetitive` combines this with stopping.

In a `Word` the newest job comes first. `Solvable B N s` says that the linear
program with weights up to `B` and words of length at most `N` has a solution
of value `s`, and `program k` is the infimum of these `s`. The number `opt u` is
defined by a recursion. `IntervalScheduling.opt_greatest` in `Program.lean`
proves that it is the largest weight of a set of jobs without conflicts, for
all release times for which the word stands.

`UnitIntervals.shares` checks the two percentages in the README of the result:
$15279/29258$ is more than 52.2%, and $1/(1+\ln2)$ is 59.1%, rounded.

## Axioms

The build checks that these ten theorems use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

| Step | Files |
|---|---|
| The model | `Model` |
| Holding probabilities give a randomized algorithm | `Realize` |
| Upper bound: slots, probabilities, one pair, mixture | `Slots`, `Mass`, `Upper`, `Total` |
| Lower bound: scaled probabilities and shortfall | `Game` |
| Lower bound: integral estimates | `Area` |
| Lower bound: first cluster | `Cluster` |
| Lower bound: second cluster and repeated offer | `Lower` |
| Linear programs as lower bounds | `Program` |
| Blocks, bands, rounding and filter | `Filter`, `Value`, `Scheme` |
| Statements | `Challenge` |
