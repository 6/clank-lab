# Cycles with a prescribed number of chords

[![Checks](https://github.com/6/clank-lab/actions/workflows/exact-chords.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/exact-chords.yml)

A [chord](https://en.wikipedia.org/wiki/Chordal_graph) of a cycle in a graph is an edge that joins two vertices of the cycle but is not part of the cycle. The [chromatic number](https://en.wikipedia.org/wiki/Graph_coloring) of a graph is the least number of colors for its vertices such that adjacent vertices get different colors. A [clique](https://en.wikipedia.org/wiki/Clique_%28graph_theory%29), a set of pairwise adjacent vertices, forces many colors, but some graphs need many colors and have only small cliques. What do such graphs have to contain? Pierre Aboulker and Nicolas Bousquet conjectured in [2013](https://arxiv.org/abs/1304.1718) that for every fixed $k\ge4$ they contain a cycle with exactly $k$ chords. They proved this for $k=2$ and $k=3$, and Joonkyung Lee, Shoham Letzter and Alexey Pokrovskiy [proved it](https://doi.org/10.1017/fms.2025.10120) for $k=\ell(\ell-2)$ with $\ell\ge3$ and for all sufficiently large $k$. We prove it for every $k\ge4$. How many colors are enough depends on $k$ and on the size of the largest clique.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25583549](https://doi.org/10.5281/zenodo.25583549)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main result's wording with its Lean statement.

Theorem 1, the paper's only numbered statement, is proved in Lean, with no cited theorem assumed. Section 2 of the paper is an outline of that proof, by the same route, and not a full written proof. The cases $k\le3$ are earlier work and are not part of the Lean proof.

## Abstract

We prove that for every integer $k\ge4$ the chromatic number of a finite graph in which no cycle has exactly $k$ chords is bounded by a function of its clique number. This was conjectured by Pierre Aboulker and Nicolas Bousquet, who proved it for $k=2$ and $k=3$. The case $k=1$ is an earlier theorem of Nicolas Trotignon and Kristina Vušković, and Joonkyung Lee, Shoham Letzter and Alexey Pokrovskiy proved the conjecture for all sufficiently large $k$ and for $k=\ell(\ell-2)$ with $\ell\ge3$. The proof uses a path lemma to build a long chain of blocks, and then closes a part of the chain to a cycle. The theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 4 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the statement and the axioms it uses. [lean/README.md](lean/README.md) explains how the statement matches the paper and where each step is proved.

## Credits

Pierre Aboulker and Nicolas Bousquet posed the conjecture ([2015](https://doi.org/10.1016/j.dam.2014.08.006), Conjecture 1.2). The known cases:

- $k=1$: Nicolas Trotignon and Kristina Vušković ([2010](https://doi.org/10.1002/jgt.20405), Theorem 6.5).
- $k=2$ and $k=3$: Pierre Aboulker and Nicolas Bousquet (2015, Theorems 4.1 and 5.3).
- All sufficiently large $k$, and $k=\ell(\ell-2)$ with $\ell\ge3$: Joonkyung Lee, Shoham Letzter and Alexey Pokrovskiy ([2025](https://doi.org/10.1017/fms.2025.10120), Theorems 1.1 and 1.2).
- $k=\ell(\ell-2)$ for triangle-free graphs, earlier: Nicolas Bousquet and Stéphan Thomassé ([2015](https://perso.liris.cnrs.fr/nbousquet/wheel2.pdf), Corollary 5).

Lee, Letzter and Pokrovskiy also proved (Corollary 4.2) that for all $k$ and $\ell$ a graph whose chromatic number is large enough in terms of $k$, $\ell$ and its clique number contains an induced $K_{\ell,\ell}$ or a cycle with exactly $k$ chords. For papers on arXiv, the numbers are those of the arXiv versions. Our proof uses distance levels and parents as theirs does.

The repeated choice between paths is close to the construction of necklaces by Maria Chudnovsky, Irena Penev, Alex Scott and Nicolas Trotignon. James Davies conjectured a stronger statement about a path and one more vertex with many neighbors on it, which we do not prove. The proof is written in Lean with Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamExactChords2026,
  author = {Graham, Peter},
  title = {{Cycles with a prescribed number of chords}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/exact-chords-v1/results/exact-chords}},
  doi          = {10.5281/zenodo.25583549}
}
```
