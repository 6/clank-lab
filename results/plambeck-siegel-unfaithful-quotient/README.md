# An unfaithful impartial misère quotient map

[![Checks](https://github.com/6/clank-lab/actions/workflows/plambeck-siegel-unfaithful-quotient.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/plambeck-siegel-unfaithful-quotient.yml)

In an impartial combinatorial game, both players share the same legal moves, and under misère play the player who makes the last move loses. Within a family of games closed under moves and sums, the misère quotient merges any two positions that behave identically in every sum from that family. Thane E. Plambeck and Aaron N. Siegel defined a quotient map to be faithful if merged positions always share the same normal-play Sprague–Grundy value, and Siegel asked in 2006 whether every quotient map is faithful (listed by Richard J. Nowakowski as E12(1)). We show that the answer is no by exhibiting a single finite game whose closure under moves and sums has a normal misère quotient of order 14—isomorphic as a monoid with its losing set to the quotient of Plambeck's heptagon coin game, where the quotient map is faithful—in which two generators map to the same class while having normal-play Grundy values 2 and 1. [Impartial game](https://en.wikipedia.org/wiki/Impartial_game) · [Siegel's open problem](https://arxiv.org/pdf/math/0612616#page=32) · [Nowakowski's E12(1)](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=32).

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25072623](https://doi.org/10.5281/zenodo.25072623)

## Abstract

We answer a question of Siegel and of Plambeck and Siegel in the negative: an impartial misère quotient map need not preserve normal-play Sprague–Grundy values, even when the quotient is finite and normal. Plambeck and Siegel called a misère quotient map faithful if games in the same class have equal normal-play Grundy values. They noted that no unfaithful map was known, and proved that for a finite regular quotient with a faithful map, multiplying by the kernel identity determines the Grundy value. Siegel asked whether every quotient map is faithful and observed that an unfaithful map requires more than two losing classes; the question is problem E12(1) in Nowakowski's list of unsolved problems in combinatorial games. We construct a single finite impartial game whose closure under moves and sums has a normal misère quotient of order 14 with four losing classes; as a monoid with its losing set, this quotient is isomorphic to that of Plambeck's heptagon coin game, where the quotient map is faithful. In our realization, two generators map to the same misère class while having normal-play Grundy values 2 and 1, showing that faithfulness cannot be dropped from Plambeck and Siegel's kernel theorem. The game-theoretic core of the theorem is formally verified from the definitions in Lean 4 without external libraries and independently confirmed by two standalone programs.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With Lean 4 installed, verify the formal proof from this folder (allow a few seconds; no external Lean packages are needed):

```sh
cd lean && lake build
```

With Python 3, a C++17 compiler, and a POSIX shell, run both independent standalone checkers and their mutation tests from this folder (allow a second):

```sh
sh checks/run.sh
```

See the [Lean formalization notes](lean/README.md) and the [checker documentation](checks/README.md).

## Credits

Thane E. Plambeck and Aaron N. Siegel introduced misère quotients, defined faithful quotient maps, proved the kernel correspondence for regular quotients with faithful maps, and developed the transition algebra used in our proof. Siegel posed the faithfulness problem explicitly in the 2006 lecture notes, repeated it in the 2013 textbook, counted the nonisomorphic quotients up to order 18, and observed that an unfaithful quotient map requires more than two losing classes (excluding all orders at most 10). Plambeck's heptagon coin game already realized the same 14-element monoid and losing set with a faithful map; our construction provides an unfaithful realization of it. [Plambeck and Siegel](https://arxiv.org/pdf/math/0609825v5#page=18) · [Siegel's lecture notes](https://arxiv.org/pdf/math/0612616#page=32) · [Siegel's classification](https://library.slmath.org/books/Book63/files/131105-Siegel.pdf#page=12) · [Plambeck's heptagon](https://library.slmath.org/books/Book56/files/11plambeck.pdf#page=22).

Richard K. Guy and Richard J. Nowakowski recorded the question as A15(2) in 2009, and Nowakowski listed it as E12(1) in 2015 and retained it in 2017 and 2025. The proof is formalized in Lean 4 and cross-checked with standalone Python and C++ programs; [further credits](checks/README.md#further-credits). [2009 list](https://library.slmath.org/books/Book56/files/61guy.pdf#page=11) · [2015 list](https://library.slmath.org/books/Book63/files/131106-Nowakowski.pdf#page=27) · [2017 list](https://library.slmath.org/books/Book70/files/1005.pdf#page=32) · [2025 list](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=32).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPlambeckSiegelUnfaithfulQuotient2026,
  author       = {Graham, Peter},
  title        = {{An unfaithful impartial misère quotient map}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/plambeck-siegel-unfaithful-quotient-v1/results/plambeck-siegel-unfaithful-quotient}},
  doi          = {10.5281/zenodo.25072623}
}
```
