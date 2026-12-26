# Lean proof

`Challenge.lean` states Theorem 1, Corollary 2 and Lemmas 3 and 4 of the paper with Mathlib
definitions and prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`. The explicit
finite sets in Table 1 are checked by a program outside Lean; `CommonDisk/Cover.lean` proves that the cases
it runs through are enough.

| File | Content |
| --- | --- |
| `CommonDisk/Params.lean` | tangent bound for arccos; the choice of `a` and `b` |
| `CommonDisk/Family.lean` | Lemma 3 |
| `CommonDisk/Core.lean` | Lemma 4 |
| `CommonDisk/Arc.lean`, `Slice.lean` | the share of a circle inside a disk or half-plane; areas of rings by circles |
| `CommonDisk/Main.lean` | Theorem 1 |
| `CommonDisk/Count.lean` | evenly spaced points on a circle, and how many a disk contains |
| `CommonDisk/Finite.lean` | Corollary 2 |
| `CommonDisk/Cover.lean` | what a disk contains of a finite set in general position, for Table 1 |

Lean and Mathlib are pinned at version 4.34.0. Run `lake exe cache get`, then `lake build`.
