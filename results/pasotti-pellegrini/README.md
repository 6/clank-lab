# Proof of the Pasotti–Pellegrini conjecture on near 1-factors with prescribed edge lengths

[![Checks](https://github.com/6/clank-lab/actions/workflows/pasotti-pellegrini.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/pasotti-pellegrini.yml)

At a round table with $2n+1$ seats, each of $n$ couples requests a distance from $1$ to $n$, counted the shorter way around. With nine seats, at most three of the four couples can sit three places apart. In fact, taking steps of three splits the table into three triangles, and each can hold just one such pair. In their [2014 preprint](https://arxiv.org/abs/1404.3890v1), Pasotti and Pellegrini conjectured that limits like this decide whether a [matching](https://en.wikipedia.org/wiki/Matching_(graph_theory)) exists at every odd table. Using a reflection argument from Hou, Hu and Wang, we prove that these limits suffice. You can even choose which seat stays empty.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25761547](https://doi.org/10.5281/zenodo.25761547)

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

## Abstract

We prove Pasotti and Pellegrini's conjecture on pairing all but one prescribed vertex among $v=2n+1$ vertices around a circle. A list of $n$ cyclic distances in $[1,n]$ is realizable if and only if, for every positive divisor $e$ of $v$, at most $(v-e)/2$ entries are multiples of $e$. This includes Bacher's conjecture for lengths coprime to $v$. A reflection argument adapted from Hou, Hu and Wang reduces the problem to matching along coordinate lines in a grid of odd side lengths. After reserving the one-dimensional cubes, we pair axes with odd remaining edge counts and use determinants to match the remaining vertices in binary cubes. Lean checks both directions of the characterization.

This work has not yet been reviewed by experts. The proof, the Lean formalization and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan) and Git. From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes on two cores after downloads. Lean checks the divisor criterion in both directions, once for indexed couples with a chosen empty seat and once for unordered edges with a multiset of lengths. The build checks the statements, their axioms and small examples. The [proof guide](lean/README.md) links the four steps to the Lean files.

## Credits

Anita Pasotti and Marco Antonio Pellegrini extended Mariusz Meszka's prime-order question and proved the necessary bounds. [Meszka, Pasotti and Pellegrini](https://arxiv.org/abs/2308.16553) record Roland Bacher's case of distances coprime to the table size and the general conjecture. [Benedek Kovács](https://arxiv.org/abs/2310.17433v2) gives the difference formulation. Preissmann and Mischler solved the prime case. Karasev and Petrov and Kohen and Sadofschi gave other proofs. Rosa gave constructions for particular lists.

[Google DeepMind](https://github.com/google-deepmind/formal-papers-2023/tree/09f408b0d6873cef9935e7c48e509897f2ad6c49/arxiv/2308.16553/Papers/arxiv_2308_16553)’s Lean project `formal-papers-2023` states both odd-order conjectures in [arXiv:2308.16553](https://arxiv.org/abs/2308.16553) and leaves them open. It proves necessity and formalizes Pasotti and Pellegrini's special cases (Theorem 1.1) and Preissmann and Mischler's prime case (Theorem 1.2). [@winsid96](https://github.com/lefttosolve2/open-math-agents/blob/5f284c37914d7667f7ee49b74bcd45d7be5e7958/reductions/oeis-a030077.R1.H2.R1.H2.R1.lean#L258) also formalized the prime case.

We adapt [Hou, Hu and Wang's](https://arxiv.org/abs/2612.18393) reflection switch to move an empty seat. Their potential argument also enters the companion's earlier semiprime proof. [Di and Peng](https://arxiv.org/abs/2612.26628) use reflections for the related rearrangement problem, formalized by [Alegonca](https://github.com/Alegonca/snevily-rearrangement-lean). We give a determinant proof of the sufficiency direction of [Erde's binary cube theorem](https://arxiv.org/abs/2404.03950v3) and use Lean and Mathlib throughout.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPasottiPellegrini2026,
  author = {Graham, Peter},
  title = {{Proof of the Pasotti--Pellegrini conjecture on near 1-factors with prescribed edge lengths}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/pasotti-pellegrini-v1/results/pasotti-pellegrini}},
  doi          = {10.5281/zenodo.25761547}
}
```
