# Finding a shortest solution to a square-grid coin-moving puzzle is NP-hard even when a solution is given

[![Checks](https://github.com/6/clank-lab/actions/workflows/square-grid-shortest-coin-moves.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/square-grid-shortest-coin-moves.yml)

Pick up a coin and put it on any empty square beside two other coins. Can you reach a given pattern in at most a specified number of moves? Demaine, Demaine and Verrill asked how hard it is to find the shortest solution. We show that meeting a move budget is NP-complete even for a family of patterns for which a winning sequence can always be found in polynomial time. The proof links the first visits to empty squares with the length of a shortest network connecting points on a grid. [The original question](https://library.slmath.org/books/Book42/files/decoins.pdf) · [The family of solvable patterns](https://library.slmath.org/books/Book71/files/GONC6-16.pdf)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25070355](https://doi.org/10.5281/zenodo.25070355)

## Abstract

A coin on the square grid can jump to any empty site beside at least two other coins. Demaine, Demaine and Verrill asked how hard it is to find a shortest solution. We prove that deciding whether a puzzle can be solved within a given move budget is NP-complete for a unary budget. Hardness persists when the input includes a winning play. For a binary budget the problem is NP-complete on the class where the cubic construction of Demaine, Demaine and Verrill guarantees a solution under the equal-span condition identified by Galliot, Gravier and Sivignon.

Following the Steiner tree approach of Călinescu, Dumitrescu and Pach for chip reconfiguration, we arrange the puzzle around designated sites. Each new landing in the work region must touch an earlier site, so the sites visited connect all the designated sites. Conversely, filling a scaled tree gives a play whose length matches the lower bound up to a bounded error. Lean checks the counting and the comparison with the budget. A computer verifies the junction where four tracks meet.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python 3 and Lean 4.34.0 installed, run these commands from this directory. The Python check uses the standard library. The Lean project uses the standard toolchain and builds in seconds on a single CPU.

```sh
python3 checks/check_junction.py
(cd lean && lake build)
```

The checker reports four path lengths in west, east, south and north order: 8, 8, 10 and 10. Lean checks the first-arrival count and the arithmetic that separates successive tree lengths. The paper proves the board geometry and the reduction. [Exact checks and negative controls](checks/README.md) · [Independent kernel replay](lean/README.md)

<img src="data/junction.svg" width="650" alt="Four paths from the center of a square junction to its west, east, south and north ports, alongside the occupied support squares.">

The dots and short walls supply one neighbor to each step of a colored path. A coin already placed on the preceding square supplies the second. Turning inside the junction costs a bounded number of extra moves.

## Credits

Erik Demaine, Martin Demaine and Helena Verrill posed the fewest-moves question. The Demaines later asked it specifically for square-grid puzzles. Galliot listed it again in his 2019 thesis. Demaine, Demaine and Verrill gave the cubic canonical construction. Galliot, Gravier and Sivignon identified the equal-span hypothesis needed in their Theorem 3.1. On that class the original construction supplies the witness bound for a binary move budget. [Original paper](https://library.slmath.org/books/Book42/files/decoins.pdf) · [Square-grid correction](https://library.slmath.org/books/Book71/files/GONC6-16.pdf)

Michael Garey and David Johnson proved the hardness of the source network problem. Maurice Hanan proved the grid property used to choose a shortest network. Gruia Călinescu, Adrian Dumitrescu and János Pach used rectilinear Steiner tree for shortest chip reconfiguration with path constraints. Dumitrescu and Minghui Jiang subsequently used it for continuous disk motion. Here the network comes from supports at first arrivals. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSquareGridShortestCoinMoves2026,
  author       = {Graham, Peter},
  title        = {{Finding a shortest solution to a square-grid coin-moving puzzle is NP-hard even when a solution is given}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/square-grid-shortest-coin-moves-v1/results/square-grid-shortest-coin-moves}},
  doi          = {10.5281/zenodo.25070355}
}
```
