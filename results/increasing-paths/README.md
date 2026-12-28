# No linear lower bound for increasing paths in edge-ordered complete graphs, answering a question of Bucić, Kwan, Pokrovskiy, Sudakov, Tran and Wagner

[![Checks](https://github.com/6/clank-lab/actions/workflows/increasing-paths.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/increasing-paths.yml)

Take $n$ points, join every two of them by a link, and number the links in any order you like. This is a [complete graph](https://en.wikipedia.org/wiki/Complete_graph) with an ordering of its edges. Now walk from point to point so that the numbers of the links you use keep going up and you never come back to a point. How long a walk can you always find, however the links are numbered? Václav Chvátal and János Komlós asked this in [1971](https://doi.org/10.4153/CMB-1971-028-8). In 2020, Matija Bucić, Matthew Kwan, Alexey Pokrovskiy, Benny Sudakov, Tuan Tran and Adam Zsolt Wagner [proved](https://doi.org/10.1007/s11856-020-2035-7) that a walk with $n^{1-o(1)}$ links always exists, and asked whether one can always use at least a fixed share of $n$ links. The answer is no. For every $n\ge16$ there is a numbering in which no such walk has more than $128n\log\log n/\log n$ links, and this becomes a smaller and smaller share of $n$ as $n$ grows. The share shrinks very slowly, and the bound says something new only for enormous $n$. The numbering is random, so the proof does not write one down.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25705848](https://doi.org/10.5281/zenodo.25705848)

## Abstract

In 1971, Václav Chvátal and János Komlós asked how long a path with increasing edges one can find in every ordering of the edges of the complete graph $K_n$. We show that for every $n\ge16$ some ordering has no increasing path longer than $128n\log\log n/\log n$. So no linear lower bound holds, which answers in the negative a question that Matija Bucić, Matthew Kwan, Alexey Pokrovskiy, Benny Sudakov, Tuan Tran and Adam Zsolt Wagner raised after proving the lower bound $n^{1-o(1)}$. When $n=2m$ is a power of 2, the ordering takes the edges inside each half of the vertices first, by recursion, and then the edges between the halves in the order given by a random labeling of the complete bipartite graph $K_{m,m}$. That labeling is recursive too: it splits each side into halves 0 and 1 and puts the edges between halves with the same number before the edges between halves with different numbers, where the vertices are randomly permuted, so after many edges in the first part a long continuation into the second is unlikely to stay disjoint from the vertices already visited in the first. The theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 8 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the two statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper and where each step is. [checks/README.md](checks/README.md) has further credits.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; the supporting lemmas' wording was not separately compared.

## Credits

Václav Chvátal and János Komlós posed the question. Ronald Graham and Daniel Kleitman proved that a path with about $\sqrt n$ edges always exists, and Kevin Milans improved this to order $(n/\log n)^{2/3}$. Matija Bucić, Matthew Kwan, Alexey Pokrovskiy, Benny Sudakov, Tuan Tran and Adam Zsolt Wagner proved the lower bound $n^{1-o(1)}$ and asked the question that we answer. A. R. Calderbank, Fan Chung and D. G. Sturtevant proved the upper bound $(1/2+o(1))n$ and asked whether it is sharp, which it is not.

The proof is short and uses the first moment method, a standard tool. Its main step is an ordering of a complete bipartite graph, built recursively with a random permutation of the vertices at every scale. The formal proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), the library of mathematics for Lean.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamIncreasingPaths2026,
  author = {Graham, Peter},
  title = {{No linear lower bound for increasing paths in edge-ordered complete graphs, answering a question of Bucić, Kwan, Pokrovskiy, Sudakov, Tran and Wagner}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/increasing-paths-v2/results/increasing-paths}},
  doi          = {10.5281/zenodo.25705848}
}
```
