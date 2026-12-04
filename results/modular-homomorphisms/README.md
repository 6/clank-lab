# Counting homomorphisms modulo prime powers and classifying square-free graph targets

[![Checks](https://github.com/6/clank-lab/actions/workflows/modular-homomorphisms.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/modular-homomorphisms.yml)

A [graph homomorphism](https://en.wikipedia.org/wiki/Graph_homomorphism) assigns a color to every vertex so that each edge receives an allowed pair of colors. In 2018, Göbel, Lagodzinski and Seidel showed that counting these assignments can be harder modulo a prime power than modulo the prime. We reduce that count to counts modulo a prime with some colors fixed in advance. For a target with no four-cycle, a test works at every positive modulus. It certifies that a polynomial-time algorithm exists or identifies the primes whose satisfying-assignment counts are jointly equivalent to the original count. The counting equivalences, threshold and graph classification are proved in Lean apart from the Göbel–Lagodzinski–Seidel weighted counting dichotomy for bipartite independent sets, with its membership and encoding details.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24830025](https://doi.org/10.5281/zenodo.24830025)

## Abstract

Fix a finite relational target. Counting homomorphisms to it modulo a prime power $p^a$ is polynomial-time Turing equivalent to counting modulo $p$ with some images prescribed. The latter counts use a computable list of targets induced by vertex subsets. Once $p^a$ exceeds the largest power of $p$ dividing the number of automorphisms, only the original target occurs.

Kazeminia and Bulatov classified square-free graphs (graphs with no four-cycle) at prime moduli. We extend their dichotomy to every positive modulus. A test finds a prime set $B$. If $B$ is empty, counting takes polynomial time. Otherwise the count is polynomial-time Turing equivalent to the whole tagged family of satisfying-assignment counts modulo primes in $B$, with the prime supplied in each query. We use their cycle gadget and the weighted independent-set dichotomy of Göbel, Lagodzinski and Seidel, who singled out prime powers. Lean verifies the equivalences, threshold and graph classification. The hardness proof assumes an axiom transcribing the weighted dichotomy with counting-class membership, SAT completeness and encoding translations.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From the result directory on Linux, with Lean installed through elan, Git, Python 3.9 or later and GNU time, run the following. Allow about half an hour including the library download.

```sh
sh checks/replay.sh
```

The replay rebuilds the Lean modules, checks the axiom dependencies against the eight theorem statements and tests the printed coefficients and classifications on small targets. The proof is also a [Lake project](lean/README.md).

## Credits

Faben and Jerrum explained why reducing a target by a symmetry can fail for composite moduli. Göbel, Lagodzinski and Seidel identified prime powers as the remaining question after Chinese remaindering. Their weighted counting theorem and tree path construction supply the hardness proof in forests. Göbel had already distinguished parity from counting modulo four for the four-vertex path. [Faben and Jerrum](https://theoryofcomputing.org/articles/v011a002/) · [Counting homomorphisms to trees](https://doi.org/10.1145/3460958)

Kazeminia and Bulatov classified square-free targets at a prime and developed the cycle gadget used here. Bulatov and Kazeminia classified prime-modulus graph counting and studied modular constraint problems at STACS in 2025 and 2026. Faben classified Boolean constraint counting. Guo, Huang, Lu and Xia classified the weighted Boolean case and lifted their tractable classes from an odd prime to its powers (STACS 2011, Lemma 16). The transfer here uses vertex-surjective counts and base-prime digits to recover each pinned count through a single unpinned oracle. [Prime graph dichotomy](https://arxiv.org/abs/2106.04086) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamModularHomomorphisms2026,
  author       = {Graham, Peter},
  title        = {{Counting homomorphisms modulo prime powers and classifying square-free graph targets}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/modular-homomorphisms-v1/results/modular-homomorphisms}},
  doi          = {10.5281/zenodo.24830025}
}
```
