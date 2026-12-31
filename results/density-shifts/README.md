# Density shifts that are not sofic: an answer to a question of Destombes

[![Checks](https://github.com/6/clank-lab/actions/workflows/density-shifts.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/density-shifts.yml)

Color some cells of an infinite sheet of graph paper black, but never more than $n^{1.5}$ of them in any square of side $n$, whatever $n$ is. Can this rule be enforced locally, by adding finitely many extra colors and checking only neighboring cells? Patterns that can be described this way are called sofic, a notion from [symbolic dynamics](https://en.wikipedia.org/wiki/Symbolic_dynamics) related to [Wang tiles](https://en.wikipedia.org/wiki/Wang_tile). Destombes asked this question in a [2021 thesis](https://arxiv.org/abs/2309.12241), which proves that the answer is yes for exponents below 1 that can be computed from above. We show that the answer is no for 1.5 and for every exponent strictly between 1 and 2. In dimension $d\ge2$ the answer is no for every exponent strictly between $d-1$ and $d$.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25851168](https://doi.org/10.5281/zenodo.25851168)

## Abstract

Consider the ways to mark cells of the $d$-dimensional integer grid so that every cube of side $n$, for every $n$, contains at most $n^a$ marked cells. We prove that this density shift is not sofic for every $d\ge2$ and every real $a$ with $`d-1<a<d`$, so no finite set of local rules, even with finitely many auxiliary colors, enforces the bound. The planar case $a=3/2$ answers a question of Destombes, who proved that planar density shifts are sofic for $`a<1`$ computable from above. Callard, Guillon, Paviet Salomon and Vanier extended that theorem to $`a<d-1`$ for every $d\ge2$, so $d-1$ is the threshold among the exponents below $d$ that are computable from above. The proof hides many independent pairs of bits, one bit of each pair inside a box and the other outside, so that the counting rule fails as soon as both bits of a pair are $1$. There are more pairs than the boundary of the box can keep track of. The theorem is proved in Lean from the definitions.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Git and [elan](https://github.com/leanprover/elan). From this directory run

```sh
cd lean
lake exe cache get
lake build
```

Allow about ten minutes after the downloads. The build checks the theorem and both lemmas of the paper against [definitions written out in one short file](lean/Challenge.lean), and checks that the only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [guide to the proof](lean/README.md) maps the paper to the Lean files.

The paper outlines the construction, and the Lean files contain its complete proof. The results quoted for exponents below $d-1$ are cited, not checked here.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; one supporting lemma's wording was not separately compared.

## Credits

The question is Question 2 in the conclusion of [Destombes's thesis](https://arxiv.org/abs/2309.12241), whose Theorem 4 gives the planar result below exponent 1. [Callard, Guillon, Paviet Salomon and Vanier](https://arxiv.org/abs/2609.28207) proved the corresponding result below exponent $d-1$ in every dimension $d\ge2$. Together with these theorems, ours shows that $d-1$ is the threshold among the exponents below $d$ that are computable from above.

The last step of the proof compares the information in a box with the size of its boundary. This principle is standard for showing that a shift is not sofic. [Destombes and Romashchenko](https://doi.org/10.1016/j.jcss.2022.04.002) apply it to functions of the pattern in a box whose values are ordered, and [Gladkov and Mitrofanov](https://arxiv.org/abs/2611.21008) state it in terms of nondeterministic communication complexity. The configurations it is applied to are new here. The formal proof uses Lean and the Mathlib library.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamDensityShifts2026,
  author = {Graham, Peter},
  title = {{Density shifts that are not sofic: an answer to a question of Destombes}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/density-shifts-v1/results/density-shifts}},
  doi          = {10.5281/zenodo.25851168}
}
```
