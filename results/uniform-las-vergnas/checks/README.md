# Standalone Python checks

This folder provides two independent Python checkers for the finite data in [data/H.txt](../data/H.txt) and a cross-check script linking that data to the Lean literals.

- `check.py`: reads `../data/H.txt`, completes the 12-element seed flag, checks all 239,360 ordinary and adjacent three-term Grassmann–Plücker relations, checks that the normalized replacement matrix $D$ is never constant at size 3, propagates the four-block profile bounds through the two weighted joins $F$ and $G$, checks the six size-5 endpoint splits of $G$, and checks all 42 interior and 2 endpoint splits at rank 53 on 96 elements.
- `independent.py`: independently re-implements the seed completion, checks all 366,080 three-term relations on the 13-element augmented ground set (ranks 2 to 11; ranks 1 and 12 have none), verifies the 15 mutations of $H$ (none through element 12), checks product GP symbolically, and checks all 169 splits of $F$, 625 splits of $G$, 6 size-5 row-constancy splits, and 44 rank-53 splits (plus the negative control showing that dropping the size-5 row test leaves $(5,48)$ and $(48,5)$ open in the relaxation).
- `replay.py`: checks that the Lean bit-tables in `../lean/Seed.lean` and `../lean/Grids.lean` agree exactly with all 4,096 seed signs, 64 popcounts, and 794 weight entries.
- `verify.sh`: runs `check.py`, `independent.py`, `replay.py`, and two corruption tests confirming that both Python checkers exit with status 1 on a single-sign flip in `H.txt` and on an all-positive `H.txt`.

Requires Python 3.10 or later with standard library only. From this folder:

```sh
sh verify.sh
```

To evaluate the rank-53 sign oracle $\chi(B)$ (returning $+1$ or $-1$) on any 53-subset $B$ of $0,\dots,95$ represented as a 96-bit integer mask (bit 0 = least significant bit), run from this folder:

```python
from check import seed, weights, sign
a = seed("../data/H.txt")
grids = [weights(12, 1), weights(24, 2), weights(48, 3)]
value = sign(a, mask, grids)
```
