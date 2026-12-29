# Proof of Ruda's conjecture on nine and ten equal circles in a rectangle

[![Checks](https://github.com/6/clank-lab/actions/workflows/circle-grids.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/circle-grids.yml)

Can nine identical coins fit in a rectangular tray smaller in area than a snug three-by-three square? Can ten beat two rows of five? Both the width and length of the tray can change. In a paper submitted in 1968 and printed in 1969, Mihály Ruda conjectured that neither arrangement could be improved. Ruda later stated this [circle packing](https://en.wikipedia.org/wiki/Circle_packing) bound without proof. We prove it for both counts. The coins cover at most about 78.54% of the tray. Every optimal packing is a single row, three rows of three for nine coins or two rows of five for ten. Ruda showed that staggering the rows works better with eleven.

![Optimal three-by-three and two-by-five grids, then eleven disks in staggered rows of four, three and four](data/grids.svg)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25756050](https://doi.org/10.5281/zenodo.25756050)

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main results' wording with their Lean statements; some supporting results' wording was not separately compared.

## Abstract

In a paper submitted in 1968, Ruda conjectured, and in 1974 stated without proof, that nine or ten equal disks with disjoint interiors cover at most $\pi/4$ of any rectangle containing them. We prove this bound. Equality holds exactly for a single row, a $3\times3$ grid for nine or a $2\times5$ grid for ten, with neighboring disks touching and the rectangle fitted tightly. For $n=9$ or $10$ disks of unit diameter, if the rectangle has area $n+\delta$ with $\delta<1/20000$, the centers match one of these arrangements within $\delta$ in each coordinate, up to swapping axes. We adapt Schaer's method for nine disks in a square. We divide the rectangle of possible centers into cells and bound how far each row and column of centers can deviate from a straight line. Lean checks the coverage and stability bounds, the constructions and the equality cases.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The [Lean statements](lean/Challenge.lean) give the area bounds for nine and ten, the existence of equality cases, an example beating the bound for eleven, and the bounds on side lengths and center coordinates near equality.

[Deductions.lean](lean/Deductions.lean) verifies the three-by-three and two-by-five grids and the staggered packing of eleven for every positive radius. It also proves four consequences for nine and ten disks in [Sections 1 and 2](paper/paper.pdf#page=2).

1. The disks have disjoint interiors, so the covered fraction is $n\pi r^2/(WH)$. Theorem 1 bounds this by $\pi/4$.
2. In a $2nr\times 2r$ rectangle, the centers $((2i+1)r,r)$ for $0\le i<n$ lie at least $r$ from the walls and at least $2r$ apart. This single row attains the bound.
3. To apply Theorem 2, swap axes if necessary so $W\le H$. Set $a=W/(2r)-1$ and $b=H/(2r)-1$. The center criterion gives $0\le a\le b$. Subtract $(r,r)$ from each center and divide by $2r$. The resulting points lie in $[0,a]\times[0,b]$ at pairwise distances at least one. Since $\delta=(1+a)(1+b)-n=WH/(4r^2)-n$, Theorem 2 bounds the coordinate errors in diameter units whenever $\delta<1/20000$.
4. At equality, $WH=4nr^2$ gives $\delta=0$. Both side and coordinate errors vanish for the same grid, so only the listed arrangements occur up to labeling and swapping axes.

With [elan](https://github.com/leanprover/elan) installed, run these commands from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow several gigabytes for Mathlib and about a minute on two cores for the proof build after downloading dependencies. The [Lean notes](lean/README.md) describe the independent checks of the area and stability proofs.

## Credits

Mihály Ruda's paper, [received December 20, 1968](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=15), settled the problem through eight disks with some details omitted. Ruda [conjectured the bound for nine and ten](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=11) and gave the eleven-disk example. [Lemma 3](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=2) gives the bound for both counts when the shorter side is at most $(2+\sqrt{3})r$. For ten, Ruda also stated it without proof up to $4r$. The later [Theorem 28](https://real.mtak.hu/188009/1/cut_MATFIZ_1977_3_-_4_pp203_-_237.pdf#page=16) includes wider rectangles but refers back to the earlier paper and gives no proof. [Ed Pegg Jr.](https://demonstrations.wolfram.com/OptimalRectanglesForCircles/) also listed both answers. [Boris Lubachevsky and Ronald Graham](https://arxiv.org/abs/math/0405148) treated both as conjectural. [Eckard Specht](https://doi.org/10.1016/j.cor.2012.05.011) and the [Packomania tables](https://packomania.com/crc_var/crc.html) give the best known arrangements.

For fixed shapes, [J. Schaer](https://doi.org/10.4153/CMB-1965-018-9) proved the result for nine in a square by repeatedly narrowing the possible positions. We extend this argument to independent side lengths by tracking row and column spreads separately. [Antonio Guastella and an AI coauthor](https://doi.org/10.5281/zenodo.25383988) give computer-assisted determinations of the optimal radius for nine and ten disks at selected fixed aspect ratios. We check inequalities over intervals of widths using [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCircleGrids2026,
  author = {Graham, Peter},
  title = {{Proof of Ruda's conjecture on nine and ten equal circles in a rectangle}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/circle-grids-v1/results/circle-grids}},
  doi          = {10.5281/zenodo.25756050}
}
```
