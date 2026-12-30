# Proof of Ruda's conjecture on nine and ten equal circles in a rectangle, and the optimal packing of eleven

[![Checks](https://github.com/6/clank-lab/actions/workflows/circle-grids.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/circle-grids.yml)

Can nine identical coins fit in a rectangular tray smaller in area than a snug three-by-three square? Can ten beat two rows of five? Both the width and length of the tray can change. In a paper submitted in 1968 and printed in 1969, Mihály Ruda conjectured that neither arrangement could be improved. Ruda later stated this [circle packing](https://en.wikipedia.org/wiki/Circle_packing) bound without proof. We prove it for both counts. The coins cover at most about 78.54% of the tray. Every optimal packing is a single row, three rows of three for nine coins or two rows of five for ten.

With eleven coins, Ruda found something better. Put four coins along each long edge of the tray and tuck three into the gaps between them. Boris Lubachevsky and Ronald Graham conjectured that this is the best packing. We prove that it is, and that no other arrangement fits in so small a tray. The tray measures $4$ by $1+\sqrt{3}$ in coin diameters, and the coins cover about 79.06% of it.

![Optimal packings of nine disks in a three-by-three grid, ten in a two-by-five grid and eleven in staggered rows of four, three and four](data/grids.svg)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25777494](https://doi.org/10.5281/zenodo.25777494)

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one.

## Abstract

In 1968 Ruda conjectured, and in 1974 stated without proof, that nine or ten equal disks with disjoint interiors cover at most $\pi/4$ of any rectangle containing them. We prove this bound; equality holds exactly for a single row, a $3\times3$ grid for nine or a $2\times5$ grid for ten, packed tightly with neighboring disks touching. For $n=9$ or $10$ disks of unit diameter in $[0,W]\times[0,H]$ of area $n+\delta$ with $\delta<1/20000$, the centers match one of these arrangements within $\delta$ in each coordinate, up to swapping axes. For eleven disks of radius $r$ we prove the conjecture of Lubachevsky and Graham that Ruda's staggered packing in rows of four, three and four is optimal, with area $16(1+\sqrt3)r^2$, and show that up to labeling and swapping axes no other packing attains this area. We adapt Schaer's method for nine disks in a square, dividing the rectangle of possible centers into cells and bounding the positions of the centers. All of these results are proved in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The [Lean statements](lean/Challenge.lean) give the area bounds for nine and ten, the existence of equality cases, the bounds on side lengths and center coordinates near equality, and the minimum area for eleven with the sides and centers of the optimal packing written out.

[Deductions.lean](lean/Deductions.lean) verifies the three-by-three and two-by-five grids and the staggered packing of eleven for every positive radius. It also proves four consequences for nine and ten disks in [Sections 1 and 2](paper/paper.pdf#page=2).

1. The disks have disjoint interiors, so the covered fraction is $n\pi r^2/(WH)$. Theorem 1 bounds this by $\pi/4$.
2. In a $2nr\times 2r$ rectangle, the centers $((2i+1)r,r)$ for $0\le i<n$ lie at least $r$ from the walls and at least $2r$ apart. This single row attains the bound.
3. To apply Theorem 2, swap axes if necessary so $W\le H$. Set $a=W/(2r)-1$ and $b=H/(2r)-1$. The center criterion gives $0\le a\le b$. Subtract $(r,r)$ from each center and divide by $2r$. The resulting points lie in $[0,a]\times[0,b]$ at pairwise distances at least one. Since $\delta=(1+a)(1+b)-n=WH/(4r^2)-n$, Theorem 2 bounds the coordinate errors in diameter units whenever $\delta<1/20000$.
4. At equality, $WH=4nr^2$ gives $\delta=0$. Both side and coordinate errors vanish for the same grid, so only the listed arrangements occur up to labeling and swapping axes.

For eleven disks, [Eleven/Statement.lean](lean/Eleven/Statement.lean) states the theorem and reduces it to four parts, which the other files in that folder prove. [Certificates.lean](lean/Eleven/Certificates.lean) lists 252 cases, each with the steps that rule it out or locate the centers, and Lean's kernel checks every step. [Coverage.lean](lean/Eleven/Coverage.lean) gives the largest covered fraction.

In the table below, names for eleven disks are in the namespace `Eleven`, and all others are in `Rectangle` (with `Deductions` abbreviated by `D` and `Stability` by `S`).

| Paper | Lean declarations in order |
| --- | --- |
| Theorem 1(i,ii) | `optimalNine`, `optimalTen` |
| Theorem 1(iii) | `D.eleven_general_r` |
| Lemma 1 | `packing_iff` |
| Lemma 2 | `D.coverage_eq` |
| Proposition 1(i,ii) | `D.attains_grid_nine`, `D.attains_grid_ten` |
| Proposition 1(iii,iv) | `D.attains_row_nine`, `D.attains_row_ten` |
| Theorem 2 | `S.stableNine`, `S.stableTen` |
| Proposition 2 | `D.packing_stable_nine`, `D.packing_stable_ten` |
| Proposition 3(i,ii) | `D.coverage_le_nine`, `D.coverage_le_ten` |
| Proposition 3(iii,iv) | `D.equality_nine`, `D.equality_ten` |
| Theorem 3 | `Eleven.optimalEleven` |
| Lemma 3 | `Eleven.near` |
| Lemma 4 | `Eleven.rigid` |
| Proposition 4 | `Eleven.coverage_eleven` |

With [elan](https://github.com/leanprover/elan) installed, run these commands from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow several gigabytes for Mathlib and about two minutes on two cores for the proof build after downloading dependencies. The [Lean notes](lean/README.md) describe a replay of the whole package by a second proof checker.

## Credits

Mihály Ruda's paper, [received December 20, 1968](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=15), settled the problem through eight disks with some details omitted. Ruda [conjectured the bound for nine and ten](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=11) and gave the eleven-disk packing, noting that its optimality was unproved. [Lemma 3](https://real.mtak.hu/199771/1/cut_MATFIZ_19_1_-_2_1970_pp73_-_87.pdf#page=2) gives the bound for both counts when the shorter side is at most $(2+\sqrt{3})r$. For ten, Ruda also stated it without proof up to $4r$. The later [Theorem 28](https://real.mtak.hu/188009/1/cut_MATFIZ_1977_3_-_4_pp203_-_237.pdf#page=16) includes wider rectangles but refers back to the earlier paper and gives no proof. Question 14 on the same page asks which arrangements are extremal beyond ten. [Ed Pegg Jr.](https://demonstrations.wolfram.com/OptimalRectanglesForCircles/) also listed the answers for nine and ten. [Boris Lubachevsky and Ronald Graham](https://arxiv.org/abs/math/0405148) treated both as conjectural and conjectured the optimum for eleven. [Eckard Specht](https://doi.org/10.1016/j.cor.2012.05.011) and the [Packomania tables](https://packomania.com/crc_var/crc.html) give the best known arrangements.

For fixed shapes, [J. Schaer](https://doi.org/10.4153/CMB-1965-018-9) proved the result for nine in a square by repeatedly narrowing the possible positions. We extend this argument to independent side lengths by tracking row and column spreads separately. [Antonio Guastella and an AI coauthor](https://doi.org/10.5281/zenodo.25383988) give computer-assisted determinations of the optimal radius for nine, ten and eleven disks at selected fixed aspect ratios. We check inequalities over intervals of widths using [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCircleGrids2026,
  author = {Graham, Peter},
  title = {{Proof of Ruda's conjecture on nine and ten equal circles in a rectangle, and the optimal packing of eleven}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/circle-grids-v2/results/circle-grids}},
  doi          = {10.5281/zenodo.25777494}
}
```
