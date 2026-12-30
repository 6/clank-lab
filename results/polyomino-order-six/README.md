# A polyomino of order 6: an answer to a question of Barequet, Golomb and Klarner

[![Checks](https://github.com/6/clank-lab/actions/workflows/polyomino-order-six.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/polyomino-order-six.yml)

The order of a [polyomino](https://en.wikipedia.org/wiki/Polyomino) is the smallest number of congruent copies of it that can be assembled without overlap to form a rectangle (rotations and reflections allowed; polyominoes that tile no rectangle have no order). David Klarner introduced this invariant in 1969, and Solomon Golomb asked in 1989 whether every even order occurs; Richard Stanley listed "order 6?" as open, and Gill Barequet, Solomon Golomb and David Klarner explicitly asked in the Handbook of Discrete and Computational Geometry whether a polyomino of order 6 exists. We give an explicit 38-cell hole-free staircase polyomino that tiles a 12 by 19 rectangle using six rotated copies (with no reflections) and tiles no rectangle with 1, 2, 3, 4 or 5 copies even when reflections are allowed.

<img src="figure.svg" width="680" alt="The 38-cell staircase polyomino P38 and a partition of the 12 by 19 rectangle into six rotation copies A through F">

We do not know whether a smaller polyomino of order 6 exists; whether any polyomino has an odd order greater than 5 remains unresolved (no odd order above 1 was known as of Barequet, Golomb and Klarner, 2017, prior to Hughes's order-5 preprint).

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792601](https://doi.org/10.5281/zenodo.25792601)

## Abstract

Klarner defined the order of a polyomino in 1969 as the least number of congruent copies that tile a rectangle, if any do, and Golomb asked in 1989 whether every even order occurs; Stanley and Barequet, Golomb, and Klarner single out order 6 as the smallest missing even order, with the latter explicitly asking whether a polyomino of order 6 exists. We construct an explicit hole-free staircase polyomino $P_{38}$ with 38 cells and bounding box $12 \times 5$ that has order 6. Six copies of $P_{38}$ obtained by translations and quarter-turn rotations alone, with no reflections, tile a $12 \times 19$ rectangle. Conversely, no $k$ congruent copies of $P_{38}$ tile any rectangle for $1 \le k \le 5$, even when reflections are allowed; thus $P_{38}$ has order 6 both as a free polyomino and as a one-sided polyomino. The proof of the exclusions is elementary and self-contained, and does not invoke the nonexistence of polyominoes of orders 3 or 5. Every part of the main theorem—including connectedness, hole-freeness, the $12 \times 5$ bounding box, non-rectangularity, the six-copy tiling, and all smaller-order exclusions—is formally verified in pure-kernel Lean 4 with no external dependencies, and the four non-trivial smaller factor rectangles are independently certified unsatisfiable by DRAT and LRAT proof logs.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the SAT certificates, the figure and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

The Lean proof in [Order6.lean](lean/Order6.lean) and [Challenge.lean](lean/Challenge.lean) checks `Order6.p38_order_six` directly for the explicit list `P38` (and its three parts `p38_part_i`, `p38_tiles_12x19_rotations`, `p38_no_tiling_lt_6`, plus the existential `exists_order6_polyomino`). It covers 38 distinct cells matching the staircase column heights (`p38_mem_iff`), edge-connectedness, hole-freeness (`HoleFree`), exact $12 \times 5$ bounding box (`BoundingBox`), non-rectangularity, the six-copy pure-rotation tiling of the 12 by 19 rectangle, and the nonexistence of any $k$-copy tiling for $1 \le k \le 5$ under all eight symmetries of $D_4$ (all 17 factor rectangles).

Install [elan](https://github.com/leanprover/elan) and run the Lean build from this folder (it needs no Mathlib download and takes a few seconds):

```sh
(cd lean && lake build)
```

From this folder, run the following command with Python 3. It checks the witness, both tables and both drawings, tests all 17 smaller rectangles, verifies the CNF digests, replays all four LRAT and DRAT proofs directly against their CNFs, and runs negative proof controls. If you also have `drat-trim` installed locally, you can replay each `.drat` file against the corresponding regenerated CNF independently.

```sh
sh checks/verify.sh
```

See the [Lean notes](lean/README.md) and [computational check notes](checks/README.md) for the exact scope of each check.

## Credits

David Klarner (1965, 1969) defined the order of a polyomino and constructed examples of orders 4, 18, 24 and 28. Solomon Golomb (1989) constructed polyominoes of order $4s$ for every integer $s \ge 1$ and asked whether every even order occurs. Ian Stewart and A. Wormstein (1992) proved that no polyomino has order 3. Richard Stanley (2004, revised 2005) listed "order 6?" as open, and Gill Barequet, Solomon Golomb and David Klarner (Chapter 14 of the Handbook of Discrete and Computational Geometry, 3rd edition, 2017, Fig. 14.7.6) explicitly asked whether a polyomino of order 6 exists alongside an order-2 12-omino with a six-copy tiling and Michael Reid's order-6 heptabolo.

Tyler B. Hughes (December 8, 2026, unrefereed Lean-formalized preprint) ruled out order 5. Our computer (SAT) search that located $P_{38}$ was organized using structural lemmas from Hughes's preprint, while our proof of Theorem 1 and its exclusions is self-contained and depends neither on that search nor on the order-3 or order-5 theorems.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPolyominoOrderSix2026,
  author       = {Graham, Peter},
  title        = {{A polyomino of order 6: an answer to a question of Barequet, Golomb and Klarner}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/polyomino-order-six-v1/results/polyomino-order-six}},
  doi          = {10.5281/zenodo.25792601}
}
```
