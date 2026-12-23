# Lean 4 proof

This is a standalone Lake project pinned to Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`.

```sh
lake exe cache get
lake build
```

`Challenge.lean` writes out the definitions and states the results. The build checks with `#guard_msgs in #print axioms` that each of the three depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean |
| --- | --- |
| Proposition 1 | `Challenge.limits` |
| Theorem 2 | `Challenge.main` |
| Proposition 3 | `Challenge.fixed_words` |

No published theorem is assumed.

In `Challenge.lean` the letters are numbers: `0, 1, u, v, d` of the paper are `0, 1, 2, 3, 4` of `Fin 5`, and `0, 1, a, b` are `0, 1, 2, 3` of `Fin 4`. The other files name them `z, o, u, v, d` and `i, j, a, b`, and `Challenge.lean` carries the results over.

## Files

- `Reduction.lean`: the substitutions `s`, `h` and `e`, the identity relating them, primitivity, the long palindromes, and the final contradiction from equal tile lengths.
- `Hks/Defs.lean`, `Hks/Tiling.lean`: sequences, tilings and cuts.
- `Hks/Local.lean`, `Hks/Lift.lean`: the local rules that give the cuts, and the passage from a tiled sequence to the sequence of its tiles.
- `Hks/Symmetric.lean`: reflection-symmetric sequences and the action of `h` on them.
- `Hks/Language.lean`, `Hks/Subshift.lean`: languages and subshifts.
- `Hks/NoSplit.lean`, `Hks/Runs.lean`: products that are not proper powers, and the bound on repetitions.
- `Hks/Growth.lean`, `Hks/Ratio.lean`: letter frequencies and the comparison of tile lengths.
- `Hks/Action.lean`, `Hks/Squares.lean`: the action of a competing substitution, and overlapping squares.
- `Hks/Final.lean`, `Hks/Prolong.lean`, `Hks/Words.lean`: the main theorem, its form for powers and conjugates, and the fixed words of Proposition 3.
- `Hks/Limits.lean`: the subshift as a set of limits of translates.
