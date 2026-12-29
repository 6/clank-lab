# Minimal homeomorphisms of R³ and punctured R³: Ulam's Scottish Book Problem 115 in dimension three

[![Checks](https://github.com/6/clank-lab/actions/workflows/scottish-115.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/scottish-115.yml)

Imagine moving every point in space by one continuous rule that can also be undone continuously. Such a rule is a [homeomorphism](https://en.wikipedia.org/wiki/Homeomorphism). Starting anywhere, can you get as close as you like to any destination just by repeating the rule or its inverse? In his 2015 commentary on [Stanisław Ulam's Problem 115 in the Scottish Book](https://doi.org/10.1007/978-3-319-22897-6), John Franks recorded this question as open in three dimensions, both for all of space and for space with one point removed. We give a rule for each. The second extends to fix the missing point.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25737348](https://doi.org/10.5281/zenodo.25737348)

## Abstract

In the Scottish Book (1935–1941) Stanisław Ulam asked whether a homeomorphism of Euclidean space can have a dense orbit from every point but one. He did not specify whether to iterate only forward or in both directions. For forward orbits the answer is no, as John Oxtoby noted. We construct homeomorphisms of three-space and of three-space minus a point with every full orbit (in both directions) dense, settling the three-dimensional case of both questions John Franks listed as open in 2015. The second map extends to fix the missing point, the only point whose full orbit is then not dense. Our proof, formalized in Lean, adapts Anosov and Katok's approximation by conjugation and Fathi and Herman's circle action construction to fix one or two points on the three-sphere, viewed as three-space with a point at infinity.

The proof, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Git and [elan](https://github.com/leanprover/elan). From this directory run

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes after the downloads. The build checks the two spaces, the extension and the construction on the sphere. It checks the statements against [explicit definitions](lean/Challenge.lean) and checks that the only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [guide to the proof](lean/README.md) maps the paper to the Lean files.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

## Credits

[Ulam](https://www.osti.gov/servlets/purl/7218289#page=39) credited Besicovitch with one dense orbit in the plane. For forward orbits John C. Oxtoby cited [Dowker](https://doi.org/10.2307/1969823) and [Homma and Kinoshita](https://doi.org/10.2969/jmsj/00530365) to rule out density from all but one point. John Franks recalled [Gottschalk's obstruction](https://doi.org/10.1090/S0002-9904-1944-08262-1) to density of every forward orbit and asked about full orbits. [Le Calvez and Yoccoz](https://doi.org/10.2307/2952463) ruled out minimal homeomorphisms of the finitely punctured plane. [Franks](https://doi.org/10.1215/ijm/1255985102) gave another proof. [Hernández-Corbato, Le Calvez and Ruiz del Portal](https://doi.org/10.2140/gt.2013.17.2977) ruled out orientation-reversing examples on all of three-space.

We adapt [Anosov and Katok's approximation by conjugation](https://www.mathnet.ru/eng/mmo237) and [Fathi and Herman's circle action construction](https://www.numdam.org/item/AST_1977__49__37_0/). Katok announced the case of free actions in 1972. Citing Stepanoff flows, Fathi and Herman also describe how to change time in a minimal flow to remove a point. [Pries](https://arxiv.org/abs/1605.08873v2) used this idea on punctured surfaces of genus one and two. We slow periodic maps near one or two points on the three-sphere. We use Lean and Mathlib throughout.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamScottish1152026,
  author = {Graham, Peter},
  title = {{Minimal homeomorphisms of R³ and punctured R³: Ulam's Scottish Book Problem 115 in dimension three}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/scottish-115-v1/results/scottish-115}},
  doi          = {10.5281/zenodo.25737348}
}
```
