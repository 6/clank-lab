# Cartesian products of two nontrivial connected graphs are freely solvable in peg solitaire

[![Checks](https://github.com/6/clank-lab/actions/workflows/peg-solitaire-products.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/peg-solitaire-products.yml)

Fill every vertex of a graph with a peg, apart from one starting hole. A peg jumps over a neighboring peg into a hole, removing the peg it jumped. In 2021 Kreh and de Wiljes asked whether every choice of starting hole can lead to a single peg on a Cartesian product. We prove this for every pair of finite connected graphs with at least two vertices each. This includes products of two stars and products with a solvable factor. [Peg solitaire](https://mathworld.wolfram.com/PegSolitaire.html) · [The original conjectures](https://doi.org/10.1007/s00373-021-02289-7)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25068753](https://doi.org/10.5281/zenodo.25068753)

## Abstract

In peg solitaire a jump removes a peg. A graph is freely solvable if play can end with one peg from every choice of starting hole. We prove that the Cartesian product of any two finite connected graphs with at least two vertices each is freely solvable. This settles Conjecture 2 of Kreh and de Wiljes (2021) and, as a corollary, Conjecture 1. They solved products of two stars from some starting hole, joined grids across a square, and paused ladder plays at a pair of sites with one peg and one hole to attach further paths along a tree. They suggested splitting the factors into stars and paths. We cover each factor by disjoint stars. On each resulting tile we can start with any hole, finish at any chosen neighbor, and find a peg and a hole together in each row and column during the play. Starting from four small boards, we build these plays by removing two leaves at a time and treating two-site rows separately. We join the tiles along a spanning tree. Python and Lean check the finite plays. Lean also checks how the plays fit together, assuming two facts about their placement that we prove on paper.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, use Python 3 and Lean 4.34.0. The Python checker uses the standard library. The Lean project has no external dependencies.

```sh
python3 checks/check.py --macros data/macros.json --bases data/basis.json
(cd lean && lake build)
```

The replay checks eight move patterns for clearing two rows and 16 plays on small boards. Lean checks the moves, their assembly and the conditional theorem. Sections 2–3 of the paper prove that the local moves fit every required board and that the boards can be joined. [Move-list format](checks/README.md) · [Lean statement and assumptions](lean/README.md)

<img src="data/figure.svg" width="650" alt="Five copies of a board with two rows of three points. Blue arrows show four jumps, and the number of pegs falls from five to one.">

A complete play on a small board. Filled dots are pegs and open circles are holes. In each jump, a peg follows the arrow into a hole, and the orange peg it passes is removed. One peg is left.

## Credits

Kreh and de Wiljes proved ordinary solvability for two stars in Theorem 5 of their 2021 paper and posed the free version in Remark 1. In the proof of Theorem 2, case 3, they open a second grid across a square and solve it to a corner before jumping back. In the proof of Theorem 3 they use a moment when a two-vertex fiber contains exactly one peg. Our construction uses both ideas and supplies the prescribed final peg and mixed fibers needed for a tree of star products. [Kreh and de Wiljes (2021)](https://doi.org/10.1007/s00373-021-02289-7)

Beeler and Hoilman introduced peg solitaire on graphs and proved ordinary product solvability when each factor is solvable or distance 2-solvable. Beeler, Gray and Hoilman asked whether their theorem extends to unsolvable factors. Beeler and Gray established free solvability for grids. [Beeler and Hoilman (2011)](https://doi.org/10.1016/j.disc.2011.07.006) · [Beeler and Gray (2013)](https://doi.org/10.1155/2013/605279)

De Wiljes and Kreh later discussed the general question in section 4.4 of their survey. [Survey](https://doi.org/10.1142/S1793557123500596)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPegSolitaireProducts2026,
  author       = {Graham, Peter},
  title        = {{Cartesian products of two nontrivial connected graphs are freely solvable in peg solitaire}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/peg-solitaire-products-v1/results/peg-solitaire-products}},
  doi          = {10.5281/zenodo.25068753}
}
```
