# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the paper's results with Mathlib's definitions, tests the definitions on small examples and lists the axioms used.

- `Challenge.circuit` is Theorem 1.
- `Challenge.words` is Corollary 2, for words of length $n+1$.
- `Challenge.figure_tour` checks the list in Figure 1.

The proof is in the `Tour` folder. A word $v$ with first letter $a$ is extended by two letters in four ways, `ss` ($aav$), `so` ($\bar aav$), `oo` ($\bar a\bar av$) and `os` ($a\bar av$).

| Step of Section 2 of the paper | File |
| --- | --- |
| Patterns of polynomials are the words with few changes | [Geometry.lean](Tour/Geometry.lean), [Theorem.lean](Tour/Theorem.lean) |
| No circuit when $n$ and $k$ are even | [Parity.lean](Tour/Parity.lean) |
| Permutations along edges, joining two cycles at a square | [Perms.lean](Tour/Perms.lean) |
| The four rows and the detours, for general $k$ | [Step.lean](Tour/Step.lean) |
| Words with at most two changes | [Two.lean](Tour/Two.lean), [Intervals.lean](Tour/Intervals.lean) |
| The properties carried along | [Level.lean](Tour/Level.lean) |
| The step for $k=3$, for $5\le k\le n-2$ and for the two largest $k$ | [Odd.lean](Tour/Odd.lean) |
| The step for $k=4$ | [Four.lean](Tour/Four.lean) |
| The cube | [Cube.lean](Tour/Cube.lean), [Double.lean](Tour/Double.lean) |
| The start $n=5$ and the induction | [Base.lean](Tour/Base.lean), [Next.lean](Tour/Next.lean) |
| Even length | [Even.lean](Tour/Even.lean) |
| Mathlib's Hamiltonian graphs | [Ham.lean](Tour/Ham.lean), [ListCycle.lean](Tour/ListCycle.lean), [Bridge.lean](Tour/Bridge.lean), [Convert.lean](Tour/Convert.lean) |

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Two translations are not formalized: a region of the arrangement is given by its sign vector, two regions sharing a facet when exactly one sign differs, and the odd-even invariant is the difference between the numbers of regions with an even and an odd number of minus signs.
