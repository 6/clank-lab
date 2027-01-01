# Fox and geese on four and six files

[![Checks](https://github.com/6/clank-lab/actions/workflows/four-file-fox-geese.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/four-file-fox-geese.yml)

A fox and geese move diagonally on one color of a checkerboard. Aaron Siegel drew four formations in 2009 and asked how a fox's position affects the value of the game when played alongside other games. On four columns and at least five rows, put geese on b and d of the top row, or on b of the top row and c of the next. Every playable fox square below the top row has value over when free. The top-right corner in the second setup is worth the height minus one. On six columns and at least eight rows, place geese on b, d and f of the top row. Below it, free playable fox squares alternate by row between star and zero, starting with star. Moving the f-goose down-left to e on the second row swaps star and zero. By itself, zero is a win for the second player and star for the first. [Siegel’s Figures 16 and 17](https://library.slmath.org/books/Book56/files/12siegel.pdf#page=18) and [Nowakowski’s questions B9(6) and (7)](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=19).

<img src="data/figure.svg" width="620" alt="Two boards of six columns and eight rows with three geese near the top. Zeros and stars fill alternate rows, in opposite order on the two boards.">

Who wins on a six-column board, for each square the fox might stand on. Rows alternate between 0 and star, and one goose move (orange) swaps the two. G marks a goose.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25065763](https://doi.org/10.5281/zenodo.25065763)

## Abstract

Siegel conjectured value diagrams for Fox and Geese on four and six columns from experimental evidence. The questions appear as B9(6) and B9(7) in the Guy–Nowakowski problem list. On four columns, with the northern geese at the top edge and at least five ranks, every free fox square has value over except the staggered formation's unlabeled corner, worth the board height minus one. The three exceptions drawn in the level formation (one zero and two switches from over to zero) occur when at least one rank lies behind the geese and at least five ranks remain from the northern geese through the bottom. On six columns, if that depth is at least eight, the labeled free squares alternate by rank between zero and star, with opposite parities in the two formations, as conjectured. Total height alone does not imply either backfield pattern. Deleting pairs of empty ranks gives finite certificates for the comparison games.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this folder, run the following command with Python 3, a C++17 compiler, xz and a POSIX shell. Allow about two minutes and 400 MiB of temporary disk space.

```sh
sh checks/run.sh
```

Two independent programs check each supplied certificate for both comparisons at every starting position covered by the finite reduction. The paper proves the corner value separately.

## Credits

Aaron N. Siegel drew the four- and six-file diagrams and explained Conway’s comparison theorem for games with cycles. The earlier eight-file work of Elwyn Berlekamp and Siegel supplied the setting. Richard K. Guy and Richard J. Nowakowski recorded the four- and six-file questions in 2009, and Nowakowski retained them in the 2025 problem list. Their coordinates make it possible to distinguish the top edge from a board with empty ranks behind the geese. [Original problem list](https://library.slmath.org/books/Book56/files/61guy.pdf#page=15).

The proof uses Siegel’s comparison criterion to turn a proposed equality into two survival strategies. Deleting pairs of empty ranks gives a finite test of each strategy. Independent programs check each table by enumerating the possible moves in two ways. The [checker notes](checks/README.md) describe how the table is read.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamFourFileFoxGeese2026,
  author       = {Graham, Peter},
  title        = {{Fox and geese on four and six files}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/four-file-fox-geese-v1/results/four-file-fox-geese}},
  doi          = {10.5281/zenodo.25065763}
}
```
