# An abelian quadratically saturated infinite word

[![Checks](https://github.com/6/clank-lab/actions/workflows/abelian-quadratic-saturation.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/abelian-quadratic-saturation.yml)

A [word](https://en.wikipedia.org/wiki/Combinatorics_on_words) is a sequence of letters. Two stretches of consecutive letters are abelian equivalent when they use each letter equally often, that is, when they have the same [Parikh vector](https://en.wikipedia.org/wiki/Parikh%27s_theorem). A window of length $n$ has about $n^2/2$ stretches, so it has at most that many different letter inventories. In 2019 Avgustinovich, Cassaigne, Karhumäki, Puzynina and Saarela showed that an infinite word over two letters cannot keep a constant fraction of that maximum in every window. Fici and Puzynina's 2023 survey asks whether some larger alphabet allows it. We construct one infinite word over 1,025 letters in which every window of every length $n$ has at least a fixed positive multiple of $n^2$ different inventories. Whether three letters, or any number from three to 1,024, suffice remains open.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123112](https://doi.org/10.5281/zenodo.25123112)

## Abstract

A factor of a word is a block of consecutive letters, and its Parikh vector records how often each letter occurs in it. An infinite word is abelian $n^2$-saturated if, for some constant $C>0$ and every $n$, each factor of length $n$ has at least $Cn^2$ factors with pairwise different Parikh vectors. Avgustinovich, Cassaigne, Karhumäki, Puzynina, and Saarela proved that no binary infinite word has this property, while for every $\varepsilon>0$ some binary infinite word is abelian $n^{2-\varepsilon}$-saturated. Fici and Puzynina's survey asks, as Problem 99, whether abelian $n^2$-saturated infinite words exist over alphabets of cardinality more than two. We construct one over 1,025 letters: for every $n$, every factor of length $n$ has at least $n^2/(16\cdot 2^{1024}+68)$ nonempty factors with pairwise different Parikh vectors. The word is a limit of periodic words at doubly exponentially growing scales. At each scale a counting argument chooses letters so that equal-length blocks at moderate distances have different Parikh vectors, and a bound on the number of pairs of factors with equal Parikh vectors then gives the count in every window. Lean checks the theorem from the definitions. The question remains open for every alphabet with between three and 1,024 letters, including the three-letter case.

This work has not yet been reviewed by experts. The proofs, Lean formalization, and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Git and Elan installed, run the following commands from this folder. Elan installs the Lean version that `lean/lean-toolchain` pins, and `lake exe cache get` downloads the compiled Mathlib at the revision that `lean/lake-manifest.json` pins. `lake build` then builds the proof and checks which axioms the two final theorems use. Allow a few minutes on a fresh machine. The [formal statement and file guide](lean/README.md) accompany the proof.

```sh
cd lean
lake exe cache get
lake build
```

To rebuild the PDF with TeX Live and latexmk, run the following from this folder. The build takes a few seconds.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Credits

Sergey Avgustinovich, Julien Cassaigne, Juhani Karhumäki, Svetlana Puzynina and Aleksi Saarela defined abelian saturation, proved that binary infinite words cannot be abelian $n^2$-saturated, built binary words for every smaller exponent, and left larger alphabets open. Gabriele Fici and Svetlana Puzynina recorded the question as Problem 99 of their survey of abelian combinatorics on words. [Original paper](https://doi.org/10.1016/j.tcs.2018.05.013) · [Survey, Problem 99](https://arxiv.org/abs/2207.09937v2)

The geometric reading, in which a window's prefix Parikh vectors form a lattice path, connects the problem with recent work on lattice paths without three collinear vertices by Samuel Korsky, by Jeffrey Shallit, and by Stijn Cambie, Erik Kalviainen and Jeffrey Shallit. The proof uses periodic random assignments, a union bound and a binomial anti-concentration estimate, and it was formalized with Lean 4 and Mathlib. [Korsky](https://arxiv.org/abs/2608.07906v1) · [Shallit](https://arxiv.org/abs/2609.05780v2) · [Cambie, Kalviainen and Shallit](https://arxiv.org/abs/2609.20366v1)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamAbelianQuadraticSaturation2026,
  author       = {Graham, Peter},
  title        = {{An abelian quadratically saturated infinite word}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/abelian-quadratic-saturation-v1/results/abelian-quadratic-saturation}},
  doi          = {10.5281/zenodo.25123112}
}
```
