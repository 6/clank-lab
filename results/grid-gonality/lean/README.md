# Lean 4 formalization

A proof of Theorem 1, Lemma 2 and Lemma 3 of the paper in Lean 4.34.0 with Mathlib. No cited theorem is assumed. The only axioms are `propext`, `Classical.choice` and `Quot.sound`, and `Challenge.lean` contains guards that fail the build if this changes.

```sh
lake exe cache get
lake build
```

`setup-lean.sh` is an optional shortcut that downloads only the parts of Mathlib that the proof imports.

## Statements

[Challenge.lean](Challenge.lean) states the results, in terms of the definitions in [GridGonality/Defs.lean](GridGonality/Defs.lean).

| Paper | Lean |
| --- | --- |
| Theorem 1 | `Challenge.grid_gonality` |
| Theorem 1, with a minimizer that has at most one chip per vertex | `Challenge.grid_gonality_explicit` |
| Lemma 2 | `Challenge.edge_isoperimetry` |
| Lemma 3 | `Challenge.burning` |

Lengths and vertex counts are natural numbers. The fractions in the paper are multiplied out in Lean, except $N/L$ in the theorem, where the division is exact.

## Definitions

- `lap`, `LinEquiv`, `PosRank`: the operator $\Delta$, equivalence and positive rank, for divisors with values in the integers.
- `gonality`: the least natural number that is the degree of a divisor of positive rank. Degrees of such divisors are never negative, and `grid_gonality_explicit` bounds them as integers.
- `grid m`: the grid whose sides have `m i` points.
- `bd`: the number of edges leaving a set. `degIn`: the number of neighbors in a set.
- `Closed`, `burnt`: the sets at which burning stops, and the least of them that contains a given vertex.

## Where the steps are

- [Iso.lean](GridGonality/Iso.lean): the inequality for the function $\varphi$ (`scalar`) and Lemma 2.
- [Lower.lean](GridGonality/Lower.lean): the maximal firing script (`lower_bound`), for any connected graph that satisfies the conclusions of Lemmas 2 and 3.
- [Grid.lean](GridGonality/Grid.lean): Lemma 3 (`burning`), the upper bound (`endLayer_posRank`, `endLayer_deg`) and Theorem 1.
