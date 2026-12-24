# Hamiltonian circuits in the tope graphs of alternating arrangements

[![Checks](https://github.com/6/clank-lab/actions/workflows/alternating-arrangement-tour.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/alternating-arrangement-tour.yml)

Finitely many planes through one point, or [hyperplanes](https://en.wikipedia.org/wiki/Arrangement_of_hyperplanes) in higher dimension, cut space into regions. Is there a closed walk that crosses one hyperplane at a time and visits every region exactly once? Such a walk is a [Hamiltonian circuit](https://en.wikipedia.org/wiki/Hamiltonian_path) of the graph of regions. It can exist only if the regions, colored alternately in two colors, split evenly. Yvonne Kemper and Jim Lawrence showed that an even split is not always enough, and in [2016](https://arxiv.org/abs/1610.05039) asked whether it is enough for the alternating arrangements, whose hyperplanes come from points on the [moment curve](https://en.wikipedia.org/wiki/Moment_curve). We show that it is for $n\ge2$ hyperplanes in dimension $d\ge2$. The walk exists except when $n$ is even, $d$ is odd and $d\le n$. In the same way, the words of $n$ plus and minus signs with at most $k$ sign changes, for $1\le k<n$, can be listed in a circle with one sign flipped at each step exactly when $n$ or $k$ is odd.

Checked in Lean from the definitions, in terms of sign patterns; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25598260](https://doi.org/10.5281/zenodo.25598260)

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; the supporting lemmas' wording, and claims in the text that rest only on them, were not separately compared.

These are Theorem 1, Corollary 2 and Observation 3, with no cited theorem assumed. The paper defines the graph and the invariant on the patterns of signs that occur, as Lean does. That this is the graph of regions, joined when they share a facet, is [standard](https://arxiv.org/abs/2508.14538v3) and is not part of the Lean proof. Section 2 of the paper outlines the Lean proof and follows the same argument. It is not a full written proof. The paper quotes the value of the invariant from the literature, and Lean proves what it needs of it by a separate count.

## Abstract

We show that the tope graph of an alternating arrangement of $n$ hyperplanes in $\mathbb{R}^d$, with $n,d\ge2$, has a Hamiltonian circuit if and only if its odd-even invariant is zero. The graph joins two regions when they share a facet, and the invariant is the absolute difference between the numbers of regions with an even and with an odd number of minus signs in their sign vectors. The invariant, determined by Lawrence for $d\le n$, is nonzero exactly when $n$ is even, $d$ is odd and $d\le n$. For $2\le d\le n$ our result says that the words of length $n$ in two letters in which at most $k=d-1$ pairs of neighboring letters differ can be listed cyclically, flipping one letter at each step, if and only if $n$ or $k$ is odd. The result answers a question of Kemper and Lawrence, who proved the cases $d=3$ and $d=n-1$ for odd $n$. The proof is an induction on odd lengths that adds two letters at a time, followed by one step to even length. Both statements are checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build takes a few minutes more and needs about 4 GB of memory. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) match them to the paper.

## Credits

Yvonne Kemper and Jim Lawrence posed the question in [The odd-even invariant and Hamiltonian circuits in tope graphs](https://doi.org/10.1016/j.ejc.2017.10.002), prompted by a question of Vic Reiner on general arrangements. They noted that $n=d$ is the cube, and found circuits for odd $n$ when $d=3$ or $d=n-1$. Their proof for $d=n-1$ already lengthens words by two letters. The invariant and its value for these arrangements are due to Lawrence ([2006](https://doi.org/10.1016/j.ejc.2005.05.006)).

The construction, the Lean proof and the text were written by models from Anthropic. Our earlier, unpublished proof, by a model from OpenAI, relied on a theorem of T. C. Enns ([1993](https://doi.org/10.1016/0012-365X(93)90292-2)), which the present proof does not use, and some definitions and one lemma of its Lean files are kept. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamAlternatingArrangementTour2026,
  author = {Graham, Peter},
  title = {{Hamiltonian circuits in the tope graphs of alternating arrangements}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/alternating-arrangement-tour-v1/results/alternating-arrangement-tour}},
  doi          = {10.5281/zenodo.25598260}
}
```
